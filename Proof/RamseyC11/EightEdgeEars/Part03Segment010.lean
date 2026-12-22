module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part03Segment009


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group19_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, some w6983, some w440, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w129, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w414, some w274, some w14, some w1971, some w275, some w526,
  some w80, some w973, none, none, some w17, some w273, some w15, some w2168, some w289, none, some w85, some w993,
  none, none, none, some w1052, some w111, some w7327, some w1158, none, some w16, some w333, none, none,
  none, none, some w432, some w406, some w2538, none, none, none, none, none, none, none,
  none, some w87, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1250, some w1069, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1895, some w9116, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3953, some w515, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24142
]
private def group19_pathWords0 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 443868132385, 508292641825, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 15729120289, 18648507169, 23211909921, 27741758241, 31768290081, 36344969761,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211909906, 27741758226, 31768290066,
  0, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27741757971,
  31768289811, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27256303908, 31551271204, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1736786721, 1971954465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703519012, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023367766
]⟩

private def group19_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039032005175, group19_pathWords0, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group19_pathWords0.checked 18039032005175 = true from checked_of_cells (cells := group19_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w30203, some w704, some w8670, some w5067, none, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w6546,
  some w633, some w7469, some w2365, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, some w812, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w25982, some w12780, some w1282, some w12847, some w12911, none,
  some w80, some w973, none, none, some w183, some w26142, some w4329, some w11310, some w11351, none, some w85, some w993,
  none, none, none, some w1052, some w111, some w7327, some w1158, none, none, none, none, none,
  none, none, some w1599, some w1571, some w8503, some w1143, some w11499, some w9365, none, none, none, none,
  none, some w308, some w169, some w8549, some w8578, none, none, none, none, none, none, none,
  some w27134, some w174, some w2762, some w1793, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w28652, some w161,
  none, none, none, none, none, none, none, none, none, some w28996, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7780, none, some w8421, some w6069, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3957, some w1670, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7806
]
private def group19_pathWords1 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 289496668705, 361691126305, 426367293985, 507684362785, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 443868127540,
  508292636980, 591129700180, 661982181460, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14618761761, 18091645473, 23211909681, 26648025633, 31768289841, 0,
  40926266145, 45507494689, 0, 0, 14049315234, 18093541794, 22605695394, 26647955874, 31730272674,
  0, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27741757971,
  31768289811, 0, 0, 0, 0, 0, 0, 0, 23498203444,
  27256299828, 31551267124, 36945606228, 41373886292, 43506890836, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606261, 41373886341, 0, 0, 0, 0,
  0, 0, 0, 31551267126, 36945605718, 41373877622, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373886296, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506890121, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703518772, 0, 2309109332, 2585867860, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309108822, 2585867350, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867352
]⟩

private def group19_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764154102311, group19_pathWords1, 3, [3, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group19_pathWords1.checked 17764154102311 = true from checked_of_cells (cells := group19_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w11634, none, some w8017, none, none, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w6546,
  some w633, some w426, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, some w812, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w7843, some w26143, some w5523, some w18328, some w9246, none,
  some w80, some w973, none, none, some w183, some w11264, none, some w9231, none, none, some w85, some w993,
  none, none, none, some w1052, some w111, some w7327, some w1158, none, none, none, none, none,
  none, none, some w1599, some w1571, some w8503, some w1522, some w1226, none, none, none, none, none,
  none, some w308, some w169, some w1218, none, none, none, none, none, none, none, none,
  some w336, some w174, some w7949, some w1793, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w6943, some w161,
  none, none, none, none, none, none, none, none, none, some w6952, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7780, some w1788, some w17567, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14566, some w3957, none, none, none, none, none, none,
  none, none, none, some w12585
]
private def group19_pathWords2 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 289748326945, 0, 443259853345, 0, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 443868127540,
  508292636980, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14870420001, 18108422689, 22606813729, 27741758001, 30942992929, 0,
  40926266145, 45507494689, 0, 0, 14049315234, 18109270434, 0, 27703740834, 0,
  0, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27741757971,
  31768289811, 0, 0, 0, 0, 0, 0, 0, 23498203444,
  27256299828, 31551267124, 36945753684, 41373890132, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606501, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373890646, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373890136, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506951561, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703518772, 2023366964, 2309109588, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1932171350, 2309108822, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309108823
]⟩

private def group19_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764154229287, group19_pathWords2, 3, [3, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group19_pathWords2.checked 17764154229287 = true from checked_of_cells (cells := group19_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w24, some w5053, some w383, none, some w387, none, none, some w110, some w13, none, none,
  none, some w382, none, some w386, none, none, none, some w12, none, none, none, some w1219,
  none, some w1350, none, none, none, none, none, none, none, none, some w77, some w6546,
  some w633, none, none, none, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w8705, some w3883, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w3003, none, none, none, none, none,
  none, none, none, none, none, some w4431, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w25952, some w11283, some w202, some w1971, some w2254, some w526,
  some w80, some w973, none, none, some w9200, some w11282, some w203, some w2168, some w2253, none, some w85, some w993,
  none, none, none, some w26236, some w1120, some w7327, some w6912, none, none, none, none, none,
  none, none, some w1599, some w1571, some w8503, none, none, none, none, none, none, none,
  none, some w308, some w169, some w3282, some w2299, none, none, none, none, none, none, none,
  some w336, some w174, some w18922, some w10307, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w10286, some w9364,
  none, none, none, none, none, none, none, none, none, some w10311, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14459, some w1008,
  none, some w1895, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4748, none, some w8395, none, none,
  none, none, none, none, none, none, none, some w7780
]
private def group19_pathWords3 : PathTable 10 := ⟨#[
  0, 182946518065, 225323817505, 306646197025, 0, 443548279585, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 306646197010, 0, 443548279570, 0, 0,
  0, 728121033490, 0, 0, 0, 306646196755, 0, 443548279315, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 443868127540,
  508292636980, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691990, 661982050390, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982049880, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108148105,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14081890849, 19151823649, 22675039009, 27741758241, 31231419169, 36344969761,
  40926266145, 45507494689, 0, 0, 14082738594, 19151823634, 22675038994, 27741758226, 31231419154,
  0, 40926266130, 45507494674, 0, 0, 0, 19151823379, 22675038739, 27741757971,
  31231418899, 0, 0, 0, 0, 0, 0, 0, 23498203444,
  27256299828, 31551267124, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945741669, 41373878117, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373878102, 43506759766, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376052824, 43506759256,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541554569, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 878221857, 1166648097, 0, 1736786721, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1166647827, 0,
  1703518739, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703518772
]⟩

private def group19_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039032267303, group19_pathWords3, 3, [0, 2, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group19_pathWords3.checked 18039032267303 = true from checked_of_cells (cells := group19_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, some w1111, none, some w228, some w50, none, none, none, some w25,
  none, none, some w1556, none, some w227, some w56, none, none, none, none, some w27, some w344,
  some w699, none, some w598, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w275, none,
  none, none, none, none, some w436, some w51, some w15, some w1618, some w289, some w913, some w124, some w88,
  none, none, none, some w158, some w111, some w2287, some w1158, some w881, some w123, some w93, none, none,
  none, none, some w563, some w986, some w3662, none, some w2449, some w1009, none, none, none, none,
  none, some w400, some w86, none, some w1057, none, none, none, none, none, none, none,
  some w479, some w90, some w4371, some w2081, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3644, none, none, none,
  none, none, some w398, some w1641, none, none, none, none, none, none, none, none,
  some w611, some w2166, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group19_pathWords4 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508217039410, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 0, 508217039395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  508292641300, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 31768290081, 0,
  0, 0, 0, 0, 15729124626, 18630613554, 23211909906, 27180702258, 31768290066,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27180702243,
  31768289811, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27256304148, 31768289812, 0, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 41391577206, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983061522, 0, 0, 0,
  0, 0, 2557891602, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891603, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group19_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039033578063, group19_pathWords4, 3, [1, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group19_pathWords4.checked 18039033578063 = true from checked_of_cells (cells := group19_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, none, some w1125, some w614, some w11, none, none,
  none, some w2, none, some w13327, none, some w745, none, none, none, none, none, some w25,
  none, some w4021, none, some w3716, none, some w0, none, none, none, none, some w7, some w13326,
  some w112, some w311, some w31870, some w13493, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w4421, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, none, some w9233, none, none,
  some w79, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w406, none, none, some w15288, some w13255, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1200, some w1390, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9381, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1411, none, none, some w193, some w3267, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12516, none, none, some w17653, some w2740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w12658, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group19_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 0, 591147587185, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 442711508290, 0, 591146739010,
  0, 0, 0, 0, 0, 298089816595, 0, 434910103315, 0,
  591132976915, 0, 728121033235, 0, 0, 0, 0, 371390558500, 442703190100,
  508292641060, 591147398740, 654285290020, 728087597860, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654734664790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 0, 27788585521, 0, 0,
  40926265905, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27256303908, 0, 0, 40892830500, 45505474852, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43790067081, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1703519009, 0,
  0, 2557891617, 2844082737, 0, 0, 0, 0, 0, 0,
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

private def group19_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039031513623, group19_pathWords5, 2, [0, 3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group19_pathWords5.checked 18039031513623 = true from checked_of_cells (cells := group19_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w3185, some w1363, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2259,
  some w112, some w97, some w215, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2967, some w3141, some w1318, some w14, some w2747, some w275, some w1375,
  some w13143, some w283, none, none, some w17, some w51, some w15, none, some w289, none, some w267, none,
  none, none, none, some w158, some w111, some w4572, some w1158, none, some w16, some w2682, none, none,
  none, none, some w73, some w406, some w956, some w407, some w13144, some w1951, none, none, none, none,
  none, some w87, some w21, some w284, some w1160, some w2127, none, none, none, none, none, none,
  some w96, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w2897, some w37,
  none, none, none, none, none, none, none, none, none, some w2988, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w25208, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w8425, some w25209,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group19_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 442991417905, 508218218545, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 442939119700,
  508292641060, 591146415700, 661982312020, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575452721, 15728994081, 18630588961, 23211909921, 27181881393, 31768290081, 36344965681,
  41398134561, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31768290066,
  0, 41398265154, 0, 0, 0, 0, 18630613539, 23211909651, 27686963619,
  31768289811, 0, 40926265875, 45505475091, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36946736724, 41398134564, 45503116884, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 41373894501, 45503031141, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601816, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2743428897, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2553443924, 2743428900, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group19_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039039934999, group19_pathWords6, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group19_pathWords6.checked 18039039934999 = true from checked_of_cells (cells := group19_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w11635, none, some w8017, some w853, none, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w6545,
  some w633, some w426, some w215, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w6883, some w7843, some w209, some w14973, some w1761, some w9246, none,
  some w80, some w2153, none, none, some w183, some w18092, none, some w9231, some w1871, none, some w85, some w2173,
  none, none, none, some w158, some w111, none, some w1158, none, none, none, none, none,
  none, none, some w264, some w1571, some w2256, some w1522, some w1226, some w1130, none, none, none, none,
  none, some w308, some w169, some w1218, some w1160, none, none, none, none, none, none, none,
  some w336, some w174, some w7949, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w6943, some w161,
  none, none, none, none, none, none, none, none, none, some w6952, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w1895, some w11102, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7780, some w1788, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14566
]
private def group19_pathWords7 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298084506145, 0, 443259853345, 508219136545, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 443206506580,
  508292636980, 591129704020, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434026801, 14870420001, 18630613537, 23206599201, 27182799393, 30942992929, 0,
  40926266145, 45505475361, 0, 0, 14049315234, 18630281634, 0, 27703740834, 31763696034,
  0, 40926266130, 45505475346, 0, 0, 0, 18630613539, 23211909651, 0,
  31768289811, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31768289844, 36945753684, 41373890132, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606501, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373890646, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373890136, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506951561, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1736786721, 1985518113,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703518772, 2023366964, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1932171350
]⟩

private def group19_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764162093607, group19_pathWords7, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group19_pathWords7.checked 17764162093607 = true from checked_of_cells (cells := group19_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w8019, some w853, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w6546,
  some w633, none, some w215, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, some w812, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w274, some w14, some w1971, some w275, some w526,
  some w80, some w973, none, none, some w183, some w273, some w15, some w2168, some w289, none, some w85, some w993,
  none, none, none, some w1052, some w111, some w7327, some w1158, none, none, none, none, none,
  none, none, some w1599, some w1571, some w8503, none, some w1587, some w1130, none, none, none, none,
  none, some w308, some w169, none, some w1160, none, none, none, none, none, none, none,
  some w336, some w174, some w7950, some w1793, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w1895, none, none, some w2738, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7780, none, none, some w3133, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1670
]
private def group19_pathWords8 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 443794627105, 508219136545, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 443868127540,
  508292636980, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18648507169, 23211909921, 27741758241, 31768290081, 36344969761,
  40926266145, 45507494689, 0, 0, 14049315234, 18648507154, 23211909906, 27741758226, 31768290066,
  0, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27741757971,
  31768289811, 0, 0, 0, 0, 0, 0, 0, 23498203444,
  27256299828, 31551267124, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373894486, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1736786721, 0,
  0, 2557821729, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703518772, 0, 0, 2587391572, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350
]⟩

private def group19_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039040393767, group19_pathWords8, 3, [0, 3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group19_pathWords8.checked 18039040393767 = true from checked_of_cells (cells := group19_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w24, some w5053, some w383, some w1301, some w387, some w132, none, some w110, some w13, none, none,
  none, some w382, some w1300, some w386, some w131, none, none, some w12, none, none, none, some w1219,
  some w6538, some w1350, some w921, none, none, none, none, none, none, none, some w77, none,
  some w633, none, none, none, none, none, none, none, none, some w66, none, some w967,
  some w1910, none, none, none, none, none, none, none, some w74, none, some w3883, none,
  none, none, none, none, none, none, none, some w81, some w11743, none, none, none,
  none, none, none, none, none, none, some w3003, none, none, none, none, none,
  none, none, none, none, none, some w4431, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9211, some w202, some w245, some w2254, some w526,
  some w80, some w449, none, none, some w9200, some w3969, some w203, some w258, some w2253, none, some w85, some w204,
  none, none, none, some w9212, some w1120, some w1373, some w6912, none, none, none, none, none,
  none, none, some w264, some w1571, some w2256, none, none, none, none, none, none, none,
  none, some w308, some w169, some w3282, some w2299, some w2451, none, none, none, none, none, none,
  some w336, some w174, some w11497, some w10307, none, none, none, none, none, none, none, some w385,
  some w167, some w13161, none, none, none, none, none, none, none, none, some w10286, some w9364,
  none, none, none, none, none, none, none, none, none, some w10311, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1895, some w11100, none, some w5219, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4750, none, some w1670, none, none, none, none, none,
  none, none, none, none, some w2434
]
private def group19_pathWords9 : PathTable 10 := ⟨#[
  0, 182946518065, 225323817505, 306646197025, 371322364705, 443548279585, 508224447265, 0, 654820260385,
  728121033505, 0, 0, 0, 306646197010, 371322364690, 443548279570, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 306646196755, 371322364435, 443548279315, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982050390, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982053735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982049880, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108148105,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19165387297, 22675039009, 27188110113, 31231419169, 36344969761,
  40926266145, 45507564593, 0, 0, 14082738594, 19165387314, 22675038994, 27188110098, 31231419154,
  0, 40926266130, 45507564594, 0, 0, 0, 19165387299, 22675038739, 27188109843,
  31231418899, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31768289844, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945741669, 41373878117, 43506763621, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373878358, 43506759766, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506763111, 0,
  0, 0, 0, 0, 0, 0, 0, 41376052824, 43506759256,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541554569, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1736786721, 1985495841,
  0, 2555656737, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371862, 0, 2585867350, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586002791
]⟩

private def group19_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039048520231, group19_pathWords9, 3, [0, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group19_pathWords9.checked 18039048520231 = true from checked_of_cells (cells := group19_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w132, none, none, none, none, none,
  some w26, some w2, none, none, some w131, none, some w228, some w50, none, none, none, some w25,
  none, none, some w921, none, some w227, some w56, none, none, none, none, some w27, none,
  some w699, none, none, none, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, some w5908, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, some w245, some w275, none,
  none, none, none, none, none, some w51, some w15, some w258, some w289, some w913, some w124, some w88,
  none, none, none, some w158, some w111, some w1373, some w1158, some w881, some w123, some w93, none, none,
  none, none, some w563, some w986, some w3662, none, none, none, none, none, none, none,
  none, some w675, some w86, none, some w6153, some w1542, none, none, none, none, none, none,
  some w725, some w90, some w10290, some w2081, none, none, none, none, none, none, none, some w781,
  some w113, some w13175, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17215, some w1008,
  none, none, some w11102, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4748, none, none, some w17426, none,
  none, none, none, none, none, none, none, none, some w1685
]
private def group19_pathWords10 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508224447250, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265169255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27188110113, 31768290081, 0,
  0, 0, 0, 0, 0, 18630613554, 23211909906, 27188110098, 31768290066,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31768289811, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27256304148, 31768289812, 0, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 41373960037, 43789879141, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41391573078, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43789878631, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 849970497, 1166648097, 0, 0, 1985518113,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1166647827, 0,
  0, 1985495331, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371284
]⟩

private def group19_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039048258063, group19_pathWords10, 3, [0, 2, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group19_pathWords10.checked 18039048258063 = true from checked_of_cells (cells := group19_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, some w38, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, some w25,
  none, none, some w921, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w215, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w4861, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w14, some w245, some w275, some w1375,
  some w79, some w283, none, none, some w17, some w51, some w15, some w258, some w289, none, some w267, none,
  none, none, none, some w158, some w111, some w1373, some w1158, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, some w1587, some w1130, none, none, none, none,
  none, some w87, some w21, none, some w1160, some w734, none, none, none, none, none, none,
  some w96, some w23, some w6151, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group19_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 661982299495, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 23211909921, 27188110113, 31768290081, 36344965681,
  40926265905, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31768290066,
  0, 41398265154, 0, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31768289811, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41373894501, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41373893718, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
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
  0, 0, 0, 0, 0, 0, 0, 2553431399, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group19_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039056646679, group19_pathWords11, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group19_pathWords11.checked 18039056646679 = true from checked_of_cells (cells := group19_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, some w132, none, some w110, some w13, none, none,
  none, some w2, none, none, some w131, none, none, some w12, none, none, none, some w25,
  none, none, some w921, none, none, none, none, none, none, none, some w77, none,
  some w633, none, some w215, none, none, none, none, none, none, some w66, none, none,
  some w1910, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, some w4861, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w14, some w245, some w275, some w526,
  some w80, some w449, none, none, some w183, some w51, some w15, some w258, some w289, none, some w85, some w204,
  none, none, none, some w158, some w111, some w1373, some w1158, none, none, none, none, none,
  none, none, some w264, some w1571, some w2256, none, some w1587, some w1130, none, none, none, none,
  none, some w308, some w169, none, some w1160, some w2451, none, none, none, none, none, none,
  some w336, some w174, some w6151, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, some w7963, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w11100, none, some w5219, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1788, none, some w3133, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2434
]
private def group19_pathWords12 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 508224447265, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982299495, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 23211909921, 27188110113, 31768290081, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27188110098, 31768290066,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31768289811, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31768289844, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41373894501, 43506763621, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373893718, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507008871, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 1985495841,
  0, 2555656737, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023366964, 0, 2587391572, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586002791
]⟩

private def group19_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039056646695, group19_pathWords12, 3, [0, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group19_pathWords12.checked 18039056646695 = true from checked_of_cells (cells := group19_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w989, some w15587, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w109,
  some w1698, none, none, some w1113, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w213, some w342, some w14, some w18376, some w1644, some w526,
  some w80, some w1334, none, none, some w183, some w349, some w15, some w1763, some w18453, none, some w85, some w1358,
  none, none, none, some w1431, some w111, some w3273, some w18452, none, none, some w176, none, none,
  none, none, some w1968, some w168, some w2389, none, some w1554, some w19300, none, none, none, none,
  none, some w146, some w1945, none, none, none, none, none, none, none, none, none,
  some w159, some w174, none, none, none, none, none, none, none, none, none, some w200,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w1499, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865
]
private def group19_pathWords13 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690810145, 509115319585, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690797140,
  509115306580, 0, 0, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 15729124641, 18631729953, 23211909921, 28078982433, 32373949729, 36344969761,
  40926266145, 45506446113, 0, 0, 14049315234, 18631729938, 23211909906, 27793175634, 31819707474,
  0, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 27793171779,
  31819703619, 0, 0, 45507564051, 0, 0, 0, 0, 23229767988,
  27793170740, 31819702580, 0, 40926257460, 45506437428, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 2019902241,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350
]⟩

private def group19_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039065035431, group19_pathWords13, 3, [0, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group19_pathWords13.checked 18039065035431 = true from checked_of_cells (cells := group19_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, none, some w431, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w72, none, none, none, none, none, none, none, none, some w66, some w1557, none,
  none, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w342, some w14, none, some w6918, some w1286,
  some w80, some w1334, none, none, some w183, some w349, some w15, none, some w1387, none, some w85, some w1358,
  none, none, none, some w1431, some w111, none, some w2290, none, none, none, none, none,
  none, none, some w1968, some w168, some w2389, some w266, none, some w1196, none, none, none, none,
  none, some w2332, some w169, none, some w1182, some w19299, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17247,
  some w1640, none, some w1499, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8388, none, some w1788, none, none, none,
  none, none, none, none, none, none, some w24116
]
private def group19_pathWords14 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 0, 517983196705, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18631729953, 23211909921, 0, 32318437921, 36946859553,
  40926266145, 45506446113, 0, 0, 14049315234, 18631729938, 23211909906, 0, 32373949794,
  0, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  32373892419, 0, 0, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 31819702580, 36946650708, 0, 45507551540, 0, 0, 0, 0,
  0, 28078904133, 32373871429, 0, 40926057285, 45506237253, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183393, 1451860769, 0, 2019902241,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860532, 0, 2023366964, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019693381
]⟩

private def group19_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039065037351, group19_pathWords14, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group19_pathWords14.checked 18039065037351 = true from checked_of_cells (cells := group19_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w137, none, none, none, some w110, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w489, some w342, some w2535, some w448, some w5817, some w526,
  some w80, some w1334, none, none, some w17, some w349, some w2592, none, none, none, some w85, some w1358,
  none, none, none, some w1431, some w9216, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, none, none, none, none, none,
  none, some w671, some w21, some w871, none, none, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23472, some w6387,
  some w1640, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17276, some w11076, none, none, none,
  none, none, none, none, none, none, some w2281
]
private def group19_pathWords15 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 362514326305, 0, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 15729054753, 18631729953, 22658261793, 27793175585, 31819707425, 36344969761,
  40926266145, 45506446113, 0, 0, 15729124674, 18631729938, 22658261778, 0, 0,
  0, 40926266130, 45506446098, 0, 0, 0, 18631729683, 22658261523, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36946650213, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983065633, 1183425313, 1451860769, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1183425043, 1451860499,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860772
]⟩

private def group19_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039065043511, group19_pathWords15, 3, [0, 2, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group19_pathWords15.checked 18039065043511 = true from checked_of_cells (cells := group19_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w24, some w5879, some w3, some w137, none, none, none, some w110, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w6553, none, none, none, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w4852, none, none, none,
  none, none, none, none, none, none, none, some w5342, some w32001, none, none, none,
  none, none, none, none, none, none, some w5351, none, none, none, none, none,
  none, none, none, none, none, some w5364, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w25963, some w342, some w2535, none, some w6918, some w526,
  some w80, some w1334, none, none, some w11253, some w349, some w2592, none, none, none, some w85, some w1358,
  none, none, none, some w1431, some w9216, none, none, none, none, none, none, none,
  none, none, some w1968, some w168, some w2389, some w9308, none, none, none, none, none, none,
  none, some w752, some w9257, some w4161, none, none, none, none, none, none, none, none,
  some w1847, some w7922, none, none, none, none, none, none, none, none, none, some w1979,
  some w10283, some w28992, none, none, none, none, none, none, none, none, some w28651, some w8593,
  none, none, none, none, none, none, none, none, none, some w28993, none, none,
  none, none, none, none, none, none, none, none, none, some w11038, none, some w6387,
  some w1640, none, none, none, none, none, none, none, none, some w9973, some w4310, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8388
]
private def group19_pathWords16 : PathTable 10 := ⟨#[
  0, 182946518065, 228815575585, 298089816865, 362514326305, 0, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  509115241300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981943110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129695335, 661982103175, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982103160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696109000585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14301043233, 18631729953, 22658261793, 0, 32318437921, 36344969761,
  40926266145, 45506446113, 0, 0, 14300973474, 18631729938, 22658261778, 0, 0,
  0, 40926266130, 45506446098, 0, 0, 0, 18631729683, 22658261523, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 31819702580, 36945605988, 0, 0, 0, 0, 0, 0,
  0, 27793170741, 31819702581, 36945605733, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605958, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373881447, 43506812551, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881448, 43506812536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506812553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714630193, 0, 1183425313, 1451860769, 0, 0,
  0, 0, 0, 0, 0, 0, 1183425298, 1451860754, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860532
]⟩

private def group19_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039065043751, group19_pathWords16, 3, [0, 1, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group19_pathWords16.checked 18039065043751 = true from checked_of_cells (cells := group19_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w2131, none, none, none, none, none, none, none, none,
  some w26, some w2130, none, none, none, none, some w228, some w50, none, none, none, some w10379,
  none, none, none, none, some w227, some w56, none, none, none, none, some w6979, some w782,
  some w6988, none, none, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, some w906, some w8072, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w7008, none, none, none, none, none,
  none, none, none, none, none, some w7013, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w342, some w3973, some w302, some w3977, none,
  none, none, none, none, some w1570, some w349, some w4143, some w303, some w5002, some w913, some w124, some w88,
  none, none, none, some w1431, some w11306, some w1121, some w11348, some w881, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1672, none, none, none, none, none, none, none,
  none, some w400, some w15081, none, none, none, none, none, none, none, none, none,
  some w479, some w90, some w3166, some w11568, none, none, none, none, none, none, none, some w1552,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w10322,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9961, none, none, none,
  none, none, some w398, some w4324, none, none, none, none, none, none, none, none,
  some w611, some w7300, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17781
]
private def group19_pathWords17 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298341475105, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298341475090, 0, 0, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 298341474835, 0, 0, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 375417090580, 435815068180,
  504266109460, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 662265157510, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157480, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637869705,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18631729953, 23463568161, 27238441761, 31516631841, 0,
  0, 0, 0, 0, 15729054738, 18631729938, 23463568146, 27238441746, 31516631826,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18631729683, 23463567891, 27238441491,
  31516631571, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175061, 31819706901, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 41391572342, 43789866886, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866856,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983065874, 0, 0, 0,
  0, 0, 2557891602, 2844152850, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891603, 2844152851, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736871049
]⟩

private def group19_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039065559631, group19_pathWords17, 3, [1, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group19_pathWords17.checked 18039065559631 = true from checked_of_cells (cells := group19_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, some w1111, none, some w228, some w50, none, none, none, some w25,
  none, none, some w1556, none, some w227, some w56, none, none, none, none, some w27, some w344,
  some w8030, none, some w598, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1570, some w349, none, none, some w8505, none, some w124, none,
  none, none, none, some w1431, none, none, some w12905, none, some w123, none, none, none,
  none, none, none, none, some w1672, none, some w2449, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w113, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9961, some w6837, none, none,
  some w2427, none, some w398, none, none, none, none, some w3950, none, none, some w6052, none,
  some w611, none, none, none, none, none, none, none, some w1685, none, some w17688, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w6071
]
private def group19_pathWords18 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508217039410, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 0, 508217039395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  509115310420, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729054738, 18631729938, 0, 0, 31760882226,
  0, 40926265650, 0, 0, 0, 0, 18631729683, 0, 0,
  31760882211, 0, 40926265635, 0, 0, 0, 0, 0, 0,
  0, 31819706900, 0, 41374217812, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983065874, 1164411186, 0, 0,
  1988731666, 0, 2557891602, 0, 0, 0, 0, 1164411171, 0,
  0, 1988731411, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 2023371284, 0, 2585888340, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586973543
]⟩

private def group19_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039067132495, group19_pathWords18, 2, [1, 2, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group19_pathWords18.checked 18039067132495 = true from checked_of_cells (cells := group19_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, none, some w1111, none, some w228, some w50, none, none, none, some w25,
  some w1589, none, some w1556, none, some w227, some w56, none, none, none, none, some w27, none,
  some w401, none, some w598, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1570, some w349, none, none, some w12932, none, some w124, none,
  none, none, none, some w1431, none, none, some w12931, none, some w123, none, none, none,
  none, none, none, none, some w1672, none, some w2449, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w113, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, some w6837, none, none,
  some w2427, none, some w398, none, none, none, none, some w3950, none, none, some w6052, none,
  some w611, none, none, none, none, none, none, none, some w1685, none, some w6072, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4548
]
private def group19_pathWords19 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 508217039410, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 0, 508217039395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729054738, 18631729938, 0, 0, 32318428066,
  0, 40926265650, 0, 0, 0, 0, 18631729683, 0, 0,
  32318427811, 0, 40926265635, 0, 0, 0, 0, 0, 0,
  0, 31819706900, 0, 41374217812, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 1164411186, 0, 0,
  1988731666, 0, 2557891602, 0, 0, 0, 0, 1164411171, 0,
  0, 1988731411, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 2023371284, 0, 2586973780, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2585871719
]⟩

private def group19_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039067133455, group19_pathWords19, 2, [1, 2, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group19_pathWords19.checked 18039067133455 = true from checked_of_cells (cells := group19_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w2131, none, none, none, none, none, none, none, none,
  some w26, some w2130, none, some w10398, some w1111, none, some w228, some w50, none, none, none, some w10379,
  none, some w11671, some w1556, none, some w227, some w56, none, none, none, none, some w6979, some w782,
  some w6988, none, some w598, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, some w906, some w8072, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w7008, none, none, none, none, none,
  none, none, none, none, none, some w7013, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w342, some w3973, some w302, some w3977, none,
  none, none, none, none, some w1570, some w349, some w4143, some w303, some w5002, some w913, some w124, some w88,
  none, none, none, some w1431, some w11306, some w1121, some w11348, some w881, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1672, none, some w2449, some w1009, none, none, none, none,
  none, some w1816, some w86, none, some w1057, none, none, none, none, none, none, none,
  some w725, some w90, some w10293, some w11568, none, none, none, none, none, none, none, some w1552,
  some w28730, some w2452, none, none, none, none, none, none, none, none, some w1576, some w10322,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6052, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w9151
]
private def group19_pathWords20 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298341475105, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298341475090, 0, 443792529970, 508217039410, 0,
  654820250530, 728121033010, 0, 0, 0, 298341474835, 0, 443792529955, 508217039395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 375417090580, 435815068180,
  504266109460, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 662265157510, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157480, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637869705,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18631729953, 23463568161, 27238441761, 31516631841, 0,
  0, 0, 0, 0, 15729054738, 18631729938, 23463568146, 27238441746, 31516631826,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18631729683, 23463567891, 27238441491,
  31516631571, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 0, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41391589206, 43789866886, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391588951, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866856,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1988731411, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586973271
]⟩

private def group19_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039067656719, group19_pathWords20, 3, [2, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group19_pathWords20.checked 18039067656719 = true from checked_of_cells (cells := group19_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, some w853, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w6553, none, some w215, none, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w342, some w14, some w1761, some w6918, some w526,
  some w80, some w1334, none, none, some w183, some w349, some w15, none, some w1871, none, some w85, some w1358,
  none, none, none, some w1431, some w111, none, none, none, none, none, none, none,
  none, none, some w1968, some w168, some w2389, none, some w1587, some w1130, none, none, none, none,
  none, some w752, some w9257, none, some w1160, none, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w1499, none, some w2430, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1788, none, some w3133, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14705
]
private def group19_pathWords21 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 508219136545, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  509115241300, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18631729953, 23211909921, 27182799393, 32318437921, 36344969761,
  40926266145, 45506446113, 0, 0, 14049315234, 18631729938, 23211909906, 0, 31763696034,
  0, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 31819702580, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793170741, 31819702581, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 2019902241,
  0, 2556773153, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023366964, 0, 2587391572, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2585867623
]⟩

private def group19_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039073424167, group19_pathWords21, 3, [0, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group19_pathWords21.checked 18039073424167 = true from checked_of_cells (cells := group19_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, none, some w853, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, none, some w215, none, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w342, some w14, some w1761, some w6918, some w526,
  some w80, some w1334, none, none, some w183, some w349, some w15, none, some w1871, none, some w85, some w1358,
  none, none, none, some w1431, some w111, none, none, none, none, none, none, none,
  none, none, some w1968, some w168, some w2389, some w1143, some w1587, some w1130, none, none, none, none,
  none, some w2332, some w169, none, some w1160, none, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w1499, none, some w2430, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1788, none, some w6069, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2434
]
private def group19_pathWords22 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 0, 508219136545, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18631729953, 23211909921, 27182799393, 32318437921, 36344969761,
  40926266145, 45506446113, 0, 0, 14049315234, 18631729938, 23211909906, 0, 31763696034,
  0, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 31819702580, 36945606228, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 28078904133, 32373871429, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 2019902241,
  0, 2556773153, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023366964, 0, 2585867860, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586002791
]⟩

private def group19_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039073428007, group19_pathWords22, 3, [0, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group19_pathWords22.checked 18039073428007 = true from checked_of_cells (cells := group19_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w30323, some w797, some w30824, some w721, some w19808, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w3869, some w97, some w3568, none, none, none, none, none, none, some w66, some w1557, none,
  none, some w19973, none, none, none, none, none, none, some w74, none, none, some w758,
  none, none, none, none, none, none, none, some w81, some w1716, some w19972, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w342, none, none, some w6918, some w526,
  some w80, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2389, some w407, some w343, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w385,
  some w28532, none, none, none, none, none, none, none, none, none, some w1904, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  none, none, some w1499, some w250, some w2430, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1788, some w11132, some w24701, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24240, some w24697, none, none, none, none, none, none, none,
  none, none, some w10049
]
private def group19_pathWords23 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760319265, 434926880545, 492470424625, 591149754145, 662303049505,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  489956148820, 591146415700, 662249637460, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 728105096005, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 728103137575, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18631729953, 0, 0, 32318437921, 36344969761,
  40926266145, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 31819702580, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 40908370215, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 0, 0, 2019902241,
  2271560481, 2556773153, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023366964, 2309125716, 2556895540, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2253664551, 2556773159, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586002792
]⟩

private def group19_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039065100839, group19_pathWords23, 2, [0, 3, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group19_pathWords23.checked 18039065100839 = true from checked_of_cells (cells := group19_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, some w627, none, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, some w62, none, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w342, some w14, some w2668, some w6918, some w526,
  some w80, some w1334, none, none, some w183, some w349, some w15, none, some w1619, none, some w85, some w1358,
  none, none, none, some w1431, some w111, none, none, none, some w3068, none, none, none,
  none, none, some w1968, some w168, some w2389, none, some w584, some w326, none, none, none, none,
  none, some w2332, some w169, none, some w282, none, none, none, none, none, none, none,
  some w336, some w174, none, some w1356, none, none, none, none, none, none, none, some w385,
  some w2213, some w2028, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1499, none, some w2430, some w25152, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12602, some w2588, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w24981
]
private def group19_pathWords24 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18631729953, 23211909921, 27182929953, 32318437921, 36344969761,
  40926266145, 45506446113, 0, 0, 14049315234, 18631729938, 23211909906, 0, 31763704194,
  0, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  0, 0, 41381487939, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 31819702580, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 28078904133, 32373871429, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 40837006695, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2019902241,
  0, 2556773153, 2739234849, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552448359, 2719171943,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721339017
]⟩

private def group19_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039069229607, group19_pathWords24, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group19_pathWords24.checked 18039069229607 = true from checked_of_cells (cells := group19_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, none, some w440, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2267, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w489, some w342, some w14, some w3270, some w275, some w526,
  some w80, some w1334, none, none, some w17, some w349, some w15, none, some w289, none, some w85, some w1358,
  none, none, none, some w1431, some w111, none, some w1158, none, some w16, some w392, none, none,
  none, none, some w510, some w406, some w484, none, none, none, none, none, none, none,
  none, some w671, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w5578, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1499, none, some w2430, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group19_pathWords25 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 0, 508292641825, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249429095, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 15729054753, 18631729953, 23211909921, 27256304673, 31768290081, 36344969761,
  40926266145, 45506446113, 0, 0, 15729124674, 18631729938, 23211909906, 0, 31768290066,
  0, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  31768289811, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27256303908, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138471, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2019902241,
  0, 2556773153, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group19_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039098589751, group19_pathWords25, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group19_pathWords25.checked 18039098589751 = true from checked_of_cells (cells := group19_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, none, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w633, none, none, none, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, some w7490, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w342, some w14, some w3830, some w275, some w526,
  some w80, some w1334, none, none, some w183, some w349, some w15, none, some w289, none, some w85, some w1358,
  none, none, none, some w1431, some w111, none, some w1158, none, none, none, none, none,
  none, none, some w1968, some w1571, some w2389, none, none, none, none, none, none, none,
  none, some w752, some w9257, none, none, none, none, none, none, none, none, none,
  some w862, some w174, some w7399, some w1793, none, none, none, none, none, none, none, some w1053,
  some w167, some w8591, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14531, some w11096, some w1788, none, none, none,
  none, none, none, none, none, some w17391, some w9128, none, none, none, none, none,
  none, none, none, none, some w7787
]
private def group19_pathWords26 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  508292636980, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982042215, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18631729953, 23211909921, 27788589601, 31768290081, 36344969761,
  40926266145, 45506446113, 0, 0, 14049315234, 18631729938, 23211909906, 0, 31768290066,
  0, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  31768289811, 0, 0, 0, 0, 0, 0, 0, 23229767988,
  27256299828, 31819702580, 0, 0, 0, 0, 0, 0, 0,
  0, 27793170741, 31819702581, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 41373882486, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 43506751591, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1486496052, 1754931508, 2023366964, 0, 0, 0, 0, 0, 0,
  0, 0, 1754931509, 2023366965, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023367510
]⟩

private def group19_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039098589991, group19_pathWords26, 3, [3, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group19_pathWords26.checked 18039098589991 = true from checked_of_cells (cells := group19_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w704, none, some w5067, none, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w633, none, some w2365, none, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, some w7490, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w12780, some w12810, some w12847, some w12911, none,
  some w80, some w1334, none, none, some w183, none, some w4329, none, some w11351, none, some w85, some w1358,
  none, none, none, some w1431, some w111, none, some w1158, none, none, none, none, none,
  none, none, some w1968, some w1571, some w2389, some w1143, some w28653, some w9365, none, none, none, none,
  none, some w2332, some w169, none, some w8578, none, none, none, none, none, none, none,
  some w336, some w174, some w3287, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, some w8591, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2735,
  some w1786, none, some w1499, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14531, none, some w1788, none, none, none,
  none, none, none, none, none, none, some w4542
]
private def group19_pathWords27 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 361691126305, 0, 507684362785, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 661982181460, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982042215, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18091645473, 22605765153, 26648025633, 31768289841, 0,
  40926266145, 45506446113, 0, 0, 14049315234, 0, 22605695394, 0, 31730272674,
  0, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  31768289811, 0, 0, 0, 0, 0, 0, 0, 23229767988,
  27256299828, 31819702580, 36945606228, 41373886548, 43506890836, 0, 0, 0, 0,
  0, 28078904133, 32373871429, 0, 41373886341, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376045174, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751591, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166500641, 1450744353, 0, 2019902241,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1486496052, 0, 2023366964, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023367493
]⟩

private def group19_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764220686887, group19_pathWords27, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group19_pathWords27.checked 17764220686887 = true from checked_of_cells (cells := group19_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, some w853, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w633, none, some w215, none, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, some w7490, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w342, some w14, some w3830, some w275, some w526,
  some w80, some w1334, none, none, some w183, some w349, some w15, none, some w289, none, some w85, some w1358,
  none, none, none, some w1431, some w111, none, some w1158, none, none, none, none, none,
  none, none, some w1968, some w1571, some w2389, none, some w1587, some w1130, none, none, none, none,
  none, some w2332, some w169, none, some w1160, none, none, none, none, none, none, none,
  some w336, some w174, some w3287, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, some w8591, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1499, none, some w2430, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2434
]
private def group19_pathWords28 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 508219136545, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982042215, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18631729953, 23211909921, 27788589601, 31768290081, 36344969761,
  40926266145, 45506446113, 0, 0, 14049315234, 18631729938, 23211909906, 0, 31768290066,
  0, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  31768289811, 0, 0, 0, 0, 0, 0, 0, 23229767988,
  27256299828, 31819702580, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 28078904133, 32373871429, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376045174, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751591, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2019902241,
  0, 2556773153, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586002791
]⟩

private def group19_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039106978343, group19_pathWords28, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group19_pathWords28.checked 18039106978343 = true from checked_of_cells (cells := group19_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w4835, none, some w2906, none, some w1733, none, some w13, none, none,
  none, some w10376, none, none, none, some w3308, none, some w12, none, none, none, some w25,
  none, some w2005, none, none, none, some w1495, none, none, none, none, some w77, some w11680,
  none, some w11707, none, some w1781, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w9494,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1090, some w209, none, some w26897, none, none,
  none, some w141, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w678, none, some w15042, none, none, none, some w1251, none, none,
  none, none, none, some w168, none, none, none, some w3550, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w29064, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12452, some w14480,
  none, some w6049, none, none, none, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2800, none, some w1385, none, none,
  none, some w2166, none, none, none, none, none, some w14555, none, none, none, some w3139,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9172
]
private def group19_pathWords29 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 289213553185, 0, 444690740305, 0, 581519485585, 0,
  728121033505, 0, 0, 0, 288121915810, 0, 0, 0, 581519481250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 444690732355, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 444690732340,
  0, 581516763700, 0, 728121020980, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696662464630, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 14335646241, 18630613537, 0, 27793171281, 0, 0,
  0, 45507564321, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611235, 0, 27793170771,
  0, 0, 0, 45507563811, 0, 0, 0, 0, 0,
  27793170740, 0, 0, 0, 45507563828, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 43542222966, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 878082193, 1129740433, 0, 1737073201, 0,
  0, 0, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413203, 0,
  1737073171, 0, 0, 0, 2844222739, 0, 0, 0, 0,
  0, 1737036340, 0, 0, 0, 2844222772, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2836542550
]⟩

private def group19_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764388455271, group19_pathWords29, 2, [0, 2, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group19_pathWords29.checked 17764388455271 = true from checked_of_cells (cells := group19_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w989, none, some w1733, some w110, some w13, none, none,
  none, some w2, none, none, none, some w1559, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w1495, none, none, none, none, some w77, some w109,
  none, some w31414, none, some w1113, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w15722,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w209, some w14, none, some w1644, some w526,
  some w80, some w1037, none, none, some w1898, some w683, some w15, some w26875, some w4151, none, some w85, some w204,
  none, none, none, some w678, some w111, some w26873, none, some w27770, none, some w176, none, none,
  none, none, some w2593, some w168, some w27191, none, some w1554, some w2175, none, none, none, none,
  none, some w146, some w169, none, none, some w1203, none, none, none, none, none, none,
  some w159, some w174, none, none, none, none, none, none, none, none, none, some w200,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w234, some w5046,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w10040, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17601, some w1581, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group19_pathWords30 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690810145, 0, 581519485585, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519517970,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 444690797140,
  0, 581517873460, 0, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 701239498870, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613537, 23211909921, 0, 32373949729, 36344969761,
  40926266145, 45507564081, 0, 0, 14049315090, 18630611250, 23211909906, 27792585810, 31763704082,
  0, 40926266130, 45507564594, 0, 0, 0, 18630611235, 23211909651, 27792581955,
  0, 36344867091, 0, 45507564051, 0, 0, 0, 0, 23211872820,
  27793170740, 31762059572, 0, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373871429, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373936726, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45385668216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2557891121, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2435995256,
  2735887992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group19_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266362023, group19_pathWords30, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group19_pathWords30.checked 18039266362023 = true from checked_of_cells (cells := group19_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w2691, none, none, none, none, none,
  some w26, some w2, some w13285, none, some w422, some w1044, some w228, some w50, none, none, none, some w25,
  some w3077, none, some w2614, some w1327, some w227, some w56, none, none, none, none, some w27, some w344,
  some w13349, some w31390, some w10443, some w7026, none, none, none, none, none, some w31, none, some w13365,
  some w2700, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w10460, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w436, none, some w15, none, none, none, some w124, some w88,
  none, none, none, none, some w111, none, none, none, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11485, some w2766, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23416, none, some w14520, none,
  none, none, some w5784, some w806, none, none, none, none, some w14519, none, none, none,
  some w611, some w2166, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11157, some w14857, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w24989
]
private def group19_pathWords31 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 517982086465, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361205556130, 0, 517983327250, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361090352995, 0, 517981947235,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517982086420, 581484319060, 654818550100, 728120893780, 0, 0, 0, 0, 0,
  444690800965, 0, 581484319045, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 696696183175, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 0, 23211909906, 0, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 23211909651, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40926159381, 45507555861, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 911481250, 0, 1450742066, 0,
  0, 0, 2587251730, 2844222226, 0, 0, 0, 0, 1450742051,
  0, 0, 0, 2557891603, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557882901, 2844222229, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721469465
]⟩

private def group19_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266366031, group19_pathWords31, 2, [1, 2, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group19_pathWords31.checked 18039266366031 = true from checked_of_cells (cells := group19_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, some w59, some w1328, none, some w11, none, none,
  none, some w2, none, some w661, none, some w31394, none, some w2929, none, none, none, some w1026,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, some w344,
  some w2910, some w13370, none, some w667, none, none, none, none, none, some w4, none, some w4644,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w10465,
  none, none, none, none, none, none, none, some w6, none, some w5916, none, none,
  none, none, none, none, none, none, some w8, some w32771, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, none, none, none, some w188,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6933, none, some w165, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w11053,
  none, none, none, some w751, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5215, none, some w25469,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6082
]
private def group19_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 517983327265, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 581492610370,
  0, 728120890690, 0, 0, 0, 283826948515, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517983326500, 581516763940, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 581492609605, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700688996470, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 701778499975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726206133880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 0, 0, 0, 36946990113,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36946989348, 0, 45507555620, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1110866065, 0, 0, 0,
  2271560241, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271548196, 0, 2836751140, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836543096
]⟩

private def group19_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827412567, group19_pathWords32, 2, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group19_pathWords32.checked 17901827412567 = true from checked_of_cells (cells := group19_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w704, some w2906, none, some w1733, none, some w13, none, none,
  none, some w19360, none, none, none, some w3308, none, some w12, none, none, none, some w25,
  none, some w2005, none, none, none, some w1495, none, none, none, none, some w77, some w8678,
  some w8037, some w11707, none, some w1781, none, none, none, none, none, some w66, none, none,
  none, some w8742, none, none, none, none, none, none, some w8036, none, none, some w9494,
  none, none, none, none, none, none, none, some w8054, none, none, none, none,
  none, none, none, none, none, none, some w8071, some w1406, none, none, none, none,
  none, none, none, none, none, some w8081, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, some w4764, some w3821, some w1282, none, some w6126, none,
  some w80, some w449, none, none, some w1898, some w683, some w11293, some w18347, some w5539, none, some w85, some w1132,
  none, none, none, some w678, some w111, none, some w5820, some w9289, none, some w1251, none, none,
  none, none, some w2593, some w168, some w18425, some w18710, some w3545, some w3550, none, none, none, none,
  none, some w10157, some w169, some w18612, none, some w2766, none, none, none, none, none, none,
  some w9272, some w18707, none, none, none, none, none, none, none, none, none, some w11441,
  some w18927, some w2349, none, none, none, none, none, none, none, none, some w11504, some w19042,
  none, none, none, none, none, none, none, none, none, some w11553, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17515, none, some w11208,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6082
]
private def group19_pathWords33 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 361691126305, 444690740305, 0, 581519485585, 0,
  728121033505, 0, 0, 0, 296678295970, 0, 0, 0, 581519481250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 444690732355, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 444690739540,
  517981951540, 581516763700, 0, 728121020980, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 696213005125, 0, 0, 0, 0,
  0, 0, 517981951030, 0, 0, 696662464630, 0, 0, 0,
  0, 0, 0, 0, 591129822055, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661984130680, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696141440905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 13599536721, 18093742625, 23211909681, 0, 32373879889, 0,
  40926266145, 45507564593, 0, 0, 14049315090, 18630611250, 22605695250, 27792593970, 31763667362,
  0, 40926266130, 45507563826, 0, 0, 0, 18630611235, 23211909651, 0,
  32373871939, 36344797731, 0, 45507563811, 0, 0, 0, 0, 23211872820,
  27793170740, 31760949812, 36945614388, 40926253620, 45507563828, 0, 0, 0, 0,
  0, 27793171221, 32373871429, 36342769941, 0, 45507555861, 0, 0, 0,
  0, 0, 0, 32373879126, 36945613878, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945728871, 41374008167, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 41375848056, 43508840056,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43538278281, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271547956, 0, 2836543060, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836543096
]⟩

private def group19_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764388459111, group19_pathWords33, 3, [3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group19_pathWords33.checked 17764388459111 = true from checked_of_cells (cells := group19_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, none, some w59, some w1328, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, some w25,
  none, none, none, some w2694, none, some w0, none, none, none, none, some w7, some w109,
  some w265, some w13366, none, some w6582, none, none, none, none, none, some w4, none, some w4644,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w5916, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, none, none, some w1673, some w188,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12936, some w5264, none, some w165, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w200,
  none, some w1347, none, none, none, none, none, none, none, none, none, some w5046,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w11053,
  none, none, some w6395, some w11137, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w12575, none, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4973, none, some w14804, none, none, none, none, none, none,
  none, none, none, some w6082
]
private def group19_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 0, 517983327265, 581519424145, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 298089816595, 0, 0, 0,
  581519452435, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517981943380, 581492609620, 0, 700507972900, 0, 0, 0, 0, 0,
  444690797125, 0, 581492609605, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 701778499975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 0, 0, 32373957921, 36946990113,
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
  0, 0, 0, 0, 0, 1110866065, 0, 0, 1985227313,
  2309186849, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2299749668, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309100391, 0, 2836604263,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836543096
]⟩

private def group19_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266366103, group19_pathWords34, 2, [0, 3, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group19_pathWords34.checked 18039266366103 = true from checked_of_cells (cells := group19_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w2691, none, none, none, none, none,
  some w26, some w2, some w730, none, some w422, some w1044, some w228, some w50, none, none, none, some w25,
  some w1589, none, some w2614, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  some w401, none, none, some w461, none, none, none, none, none, some w31, some w11698, some w13365,
  some w2700, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w10460, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w1503, some w4162,
  none, none, none, none, none, some w683, some w15, none, some w10185, some w607, some w124, some w88,
  none, none, none, some w678, some w111, none, some w2443, some w3994, some w123, some w93, none, none,
  none, none, some w563, some w82, some w18496, some w15175, some w4369, some w546, none, none, none, none,
  none, some w675, some w86, some w4354, some w564, some w1274, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, some w10335, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8401, some w4970, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527
]
private def group19_pathWords35 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 517982086465, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 517983327250, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 0, 517981947235,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 517982085445, 581484319045, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 696696183175, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 32373957953, 36945749313,
  0, 0, 0, 0, 0, 18630611250, 23211909906, 0, 32364582450,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211909651, 0,
  31763569187, 36945610083, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373880340, 36342769940, 40926159380, 45507555860, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36343259461, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43861154183, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1983521093, 2271420741, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511
]⟩

private def group19_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266366991, group19_pathWords35, 3, [4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group19_pathWords35.checked 18039266366991 = true from checked_of_cells (cells := group19_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, none, none, none,
  some w26, some w2, some w698, none, some w422, some w1044, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, some w461, none, none, none, none, none, some w31, some w2835, some w31376,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w19873, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, some w1503, some w1067,
  none, none, none, none, none, some w683, some w15, none, some w10185, some w607, some w124, some w88,
  none, none, none, some w678, some w18170, none, some w27335, some w7910, some w123, some w93, none, none,
  none, none, some w201, some w82, some w3401, some w27732, none, some w546, none, none, none, none,
  none, some w239, some w86, some w3540, some w564, some w1359, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w10335, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14520, none,
  some w17457, some w24292, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, some w4970, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group19_pathWords36 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517983327250, 581519383090,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 517983314245, 581468590405, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700722715015, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 32373957953, 36946732353,
  0, 0, 0, 0, 0, 18630611250, 23211909906, 0, 32364582450,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630611235, 22575347235, 0,
  32364582435, 36344961443, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373957140, 36341786900, 0, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946977093, 40926126405, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43861154183, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742066, 0,
  2022786402, 2271455506, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 2271420741, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group19_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827414543, group19_pathWords36, 3, [1, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group19_pathWords36.checked 17901827414543 = true from checked_of_cells (cells := group19_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w845, none, some w1044, some w228, some w50, none, none, none, some w25,
  none, some w1527, none, some w1327, some w227, some w56, none, none, none, none, some w27, some w344,
  none, some w311, none, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  none, none, none, none, some w436, some w683, some w15, some w5530, some w2444, some w10213, some w124, some w88,
  none, none, none, some w678, some w111, some w11314, some w2443, some w9289, some w123, some w93, none, none,
  none, none, some w563, some w82, some w895, some w2296, some w928, some w1588, none, none, none, none,
  none, some w400, some w86, some w958, none, some w1203, none, none, none, none, none, none,
  some w479, some w90, none, none, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2800, none, none, none, some w1295,
  none, none, none, none, none, none, none, none, none, some w6858
]
private def group19_pathWords37 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 434890119715, 0,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 591147398740, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 18630611250, 23211909906, 27136662066, 31763569202,
  36344797746, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211909651, 27136662051,
  31763569187, 36344797731, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373940564, 36945622612, 41391584852, 43513312852, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946712421, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413203, 0,
  0, 0, 2271559971, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309169492
]⟩

private def group19_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266394703, group19_pathWords37, 3, [2, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group19_pathWords37.checked 18039266394703 = true from checked_of_cells (cells := group19_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, some w845, none, some w1044, some w228, some w50, none, none, none, some w25,
  some w1589, some w1527, none, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  some w401, some w311, none, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  none, none, none, none, none, some w683, some w15, some w6456, some w2444, some w913, some w124, some w88,
  none, none, none, some w678, some w111, some w3655, some w2443, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, some w2890, some w1109, some w928, some w1588, none, none, none, none,
  none, some w675, some w86, some w958, none, some w1203, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2800, none, none, none, some w1295,
  none, none, none, none, none, none, none, none, none, some w14659
]
private def group19_pathWords38 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 434890119730, 0, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 434890119715, 0,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591147398740, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 0, 18630611250, 23211909906, 27180632482, 31763569202,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211909651, 27180632483,
  31763569187, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373872212, 36946712148, 41391584852, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946712421, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413203, 0,
  0, 0, 2271559971, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309101140
]⟩

private def group19_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266395663, group19_pathWords38, 3, [2, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group19_pathWords38.checked 18039266395663 = true from checked_of_cells (cells := group19_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w2691, none, none, none, none, none,
  some w26, some w2, some w13285, some w845, some w422, some w1044, some w228, some w50, none, none, none, some w25,
  some w3077, some w1527, some w2614, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  some w265, some w19627, some w7004, some w3204, none, none, none, none, none, some w31, none, some w11715,
  some w2700, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w11714, none, some w10460, none, none,
  none, none, none, none, none, none, some w11745, none, none, none, none, none,
  none, none, none, none, none, some w11753, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w1503, some w4162,
  none, none, none, none, none, some w683, some w15, some w6456, some w10185, some w607, some w124, some w88,
  none, none, none, some w678, some w111, some w3655, some w2443, some w3994, some w123, some w93, none, none,
  none, none, some w563, some w82, some w4788, some w13029, some w4369, some w546, none, none, none, none,
  none, some w675, some w86, some w4354, some w564, some w1274, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w9322,
  some w11506, some w10335, none, none, none, none, none, none, none, none, some w10300, some w11554,
  none, none, none, none, none, none, none, none, none, some w6520, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17458, some w1295,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4973
]
private def group19_pathWords39 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 517982086465, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361205556130, 434890119730, 517983327250, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361090352995, 434890119715, 517981947235,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517981943380, 580250646100, 654733620820, 728115590740, 0, 0, 0, 0, 0,
  444690800965, 0, 591131996485, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591131989015, 0, 696696183175, 0, 0,
  0, 0, 0, 0, 0, 0, 662018802040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696696182665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 32373957953, 36945749313,
  0, 0, 0, 0, 0, 18630611250, 23211909906, 27180632482, 32364582450,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211909651, 27180632483,
  31763569187, 36945610083, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32364443220, 36945749780, 40926159380, 45507555860, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36343259461, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946990103, 41376175127, 43861154183, 0,
  0, 0, 0, 0, 0, 0, 0, 41396027768, 43543511416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861153673, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2022786403, 2271559971, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309100391
]⟩

private def group19_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266398735, group19_pathWords39, 3, [2, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group19_pathWords39.checked 18039266398735 = true from checked_of_cells (cells := group19_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w137, none, none, none, none, none, none, none,
  some w26, some w2, some w136, some w845, none, some w1044, some w228, some w50, none, none, none, some w25,
  some w744, some w1527, none, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  none, some w311, none, some w461, none, none, none, none, none, some w31, some w833, some w3310,
  none, some w5632, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w340, some w14, none, none, none,
  none, none, none, none, some w1478, some w359, some w15, some w11311, some w2444, some w10211, some w124, some w88,
  none, none, none, some w1463, some w111, some w14993, some w2443, some w12988, some w123, some w93, none, none,
  none, none, some w563, some w82, none, some w2296, some w928, some w1588, none, none, none, none,
  none, some w675, some w86, some w13028, some w6501, some w8595, none, none, none, none, none, none,
  some w1420, some w90, none, none, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11062, none, none, some w1295,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686
]
private def group19_pathWords40 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 362514326305, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 434890119730, 0, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 362514326035, 434890119715, 0,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591147398725, 0, 700643309125, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18916942625, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15729124370, 18916942610, 23211909906, 26868226610, 31763569202,
  36343749170, 40926265650, 45507564562, 0, 0, 0, 18916942355, 23211909651, 26868226595,
  31763569187, 36343749155, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36945622612, 41391584852, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36945622597, 41391584837, 43513312837, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1416071443,
  0, 0, 2271559971, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477
]⟩

private def group19_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266402831, group19_pathWords40, 3, [2, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group19_pathWords40.checked 18039266402831 = true from checked_of_cells (cells := group19_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w4835, none, some w994, none, some w1733, none, some w13, none, none,
  none, none, none, none, none, some w3308, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w1495, none, none, none, none, some w77, some w490,
  none, some w426, none, some w10459, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w7498,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w5236, some w5523, some w5248, some w3980, some w11413,
  some w80, some w141, none, none, some w1898, some w10117, none, some w11317, some w5539, some w11412, some w85, some w142,
  none, none, none, some w678, some w111, none, none, none, none, some w11552, none, none,
  none, none, some w2593, some w168, some w1322, some w9298, some w1226, some w29044, none, none, none, none,
  none, some w752, some w169, some w1218, none, some w11551, none, none, none, none, none, none,
  some w862, some w174, none, some w29045, none, none, none, none, none, none, none, some w1053,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w1129, some w6180,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12465,
  none, none, none, some w250, none, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6856, none, some w3139,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6864
]
private def group19_pathWords41 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 289213553185, 0, 434923674145, 0, 581519485585, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 581519481250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 591129704020, 0, 696213005620, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696212993110, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18580281889, 22606813729, 27170216481, 31763671697, 36344900241,
  40926266145, 45507564321, 0, 0, 14049315090, 18075846930, 0, 27182729490, 31763667362,
  36344895906, 40926266130, 45507564306, 0, 0, 0, 18630611235, 23211909651, 0,
  0, 0, 0, 43513312851, 0, 0, 0, 0, 23211872820,
  27793170740, 32373871444, 36794758740, 41373890132, 43513312084, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36945606501, 0, 43513312069, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 43513312086, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 45384685176,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1131977249, 0, 0, 0,
  2271560481, 0, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309100372, 0, 2844222772, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719176312
]⟩

private def group19_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764388586279, group19_pathWords41, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group19_pathWords41.checked 17764388586279 = true from checked_of_cells (cells := group19_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, some w994, some w431, some w1733, some w110, some w13, none, none,
  none, some w2, none, none, none, some w1559, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w1495, none, none, none, none, some w77, none,
  some w72, some w31329, none, some w705, none, none, none, none, none, some w66, none, some w11705,
  none, some w154, none, none, none, none, none, none, some w74, none, none, some w7498,
  none, none, none, none, none, none, none, some w81, none, some w13461, none, none,
  none, none, none, none, none, none, some w94, some w32759, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, none, none, none, some w1286,
  none, some w449, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11408, none, some w1196, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w161,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  none, none, none, some w250, none, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24343, none, some w2875,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25023
]
private def group19_pathWords42 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 434923674145, 517983196705, 581519485585, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519517970,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 580803176020, 0, 728117618260, 0, 0, 0, 0, 0,
  444690731845, 0, 581475832645, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696212993110, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 701243726215, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726158099320, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 0, 0, 0, 36946859553,
  0, 45507564593, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36342239540, 0, 45507551540, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 0, 0, 0,
  2271560481, 0, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2299684660, 0, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2724545400
]⟩

private def group19_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266495015, group19_pathWords42, 2, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group19_pathWords42.checked 18039266495015 = true from checked_of_cells (cells := group19_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, some w994, none, some w1733, some w110, some w13, none, none,
  none, some w2, none, none, none, some w1559, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w1495, none, none, none, none, some w77, none,
  some w265, some w426, none, some w32389, none, none, none, none, none, some w66, none, none,
  none, some w8742, none, none, none, none, none, none, some w74, none, none, some w7498,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, none, some w3821, some w14, none, some w3980, some w526,
  some w80, some w449, none, none, some w1898, some w26166, some w15, some w11317, some w4151, none, some w85, some w204,
  none, none, none, some w678, some w111, none, none, none, none, none, none, none,
  none, none, some w2593, some w168, some w4788, some w1143, some w1226, some w10310, none, none, none, none,
  none, some w3393, some w169, some w1218, none, some w11551, none, none, none, none, none, none,
  some w3400, some w174, none, none, none, none, none, none, none, none, none, some w2811,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w2761, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  none, none, none, some w250, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24340, none, some w12645,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6082
]
private def group19_pathWords43 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 434923674145, 0, 581519485585, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519517970,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 591129704020, 0, 696212993620, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 696213005125, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696212993110, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 0, 18093742625, 23211909921, 0, 31763671697, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315090, 18626349330, 23211909906, 27182729490, 31763704082,
  0, 40926266130, 45507564594, 0, 0, 0, 18630611235, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211872820,
  27793170740, 32364443220, 36945606228, 41373890132, 43513312820, 0, 0, 0, 0,
  0, 27792581445, 32373871429, 36945606501, 0, 43513312069, 0, 0, 0,
  0, 0, 0, 32364442710, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 0, 0, 0,
  2271560481, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2299672148, 0, 2719582004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836543096
]⟩

private def group19_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266497063, group19_pathWords43, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group19_pathWords43.checked 18039266497063 = true from checked_of_cells (cells := group19_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w797, none, some w721, some w110, some w13, none, none,
  none, some w2, none, none, none, some w1559, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w1495, none, none, none, none, some w77, none,
  none, some w97, none, some w461, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w31320, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, some w25936, some w209, some w14, some w26713, some w3980, some w526,
  some w80, some w449, none, none, some w1898, some w683, some w15, some w26711, some w4151, some w18657, some w85, some w204,
  none, none, none, some w18090, some w111, none, none, some w27884, none, some w29687, none, none,
  none, none, some w26463, some w168, none, some w7914, some w343, some w8616, none, none, none, none,
  none, some w26802, some w169, some w27663, none, some w1100, none, none, none, none, none, none,
  some w27067, some w174, some w1175, some w1875, none, none, none, none, none, none, none, some w2811,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w2761, some w161,
  none, none, none, none, none, none, none, none, none, some w29295, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w2163, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10023, some w1595, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group19_pathWords44 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434926880545, 0, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519517970,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  0, 591146415700, 0, 700643309140, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 580534744150, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 14049290897, 18630613537, 23211909921, 27182397585, 31763671697, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315090, 18630611250, 23211909906, 27182340210, 31763704082,
  36795864690, 40926266130, 45507564594, 0, 0, 0, 18630224147, 23211909651, 0,
  0, 36795016515, 0, 45384951107, 0, 0, 0, 0, 23205679412,
  27793170740, 0, 36795741780, 41390601812, 45385676372, 0, 0, 0, 0,
  0, 27693486917, 32373871429, 36283421509, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 30778930262, 36945605718, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827753497, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2557891633, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2436126328,
  2721339000, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group19_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266427431, group19_pathWords44, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group19_pathWords44.checked 18039266427431 = true from checked_of_cells (cells := group19_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w84, none, none, none, none, none, none,
  some w26, some w2, some w7442, some w83, none, some w1044, some w228, some w50, none, none, none, some w25,
  some w10383, some w322, none, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  some w401, none, none, some w461, none, none, none, none, none, some w31, none, some w5620,
  none, none, none, none, none, none, none, none, some w34, none, none, some w3885,
  none, none, none, none, none, none, none, some w5083, none, none, none, none,
  none, none, none, none, none, none, some w5357, none, none, none, none, none,
  none, none, none, none, none, some w5368, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w202, some w2251, none, none,
  none, none, none, none, none, some w683, some w203, some w4774, some w2444, some w913, some w124, some w88,
  none, none, none, some w678, some w1120, some w4335, some w2443, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, some w2890, some w1109, none, some w1588, none, none, none, none,
  none, some w675, some w86, some w15220, some w9354, some w5289, none, none, none, none, none, none,
  some w725, some w90, none, some w6954, none, none, none, none, none, none, none, some w13027,
  some w7955, none, none, none, none, none, none, none, none, none, some w15316, some w8603,
  none, none, none, none, none, none, none, none, none, some w15369, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23677, none, none, some w1295,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686
]
private def group19_pathWords45 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 434991899425, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 369710635570, 434991899410, 0, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 369710635555, 434991899155, 0,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 591147394885, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700643308630, 0, 0, 0,
  0, 0, 0, 0, 591147394375, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265287800, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700639954825,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 22675039009, 27186993697, 0, 0,
  0, 0, 0, 0, 0, 18630611250, 22675038994, 27186991410, 31763569202,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630611235, 22675038739, 27186991395,
  31763569187, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373872212, 36946712148, 0, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36945618757, 41391580997, 43790206789, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 43513312342, 0, 0,
  0, 0, 0, 0, 0, 36945618247, 41391580487, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41374078072, 43789997176,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43509958537, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1417187619,
  0, 0, 2271559971, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477
]⟩

private def group19_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266625039, group19_pathWords45, 3, [2, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group19_pathWords45.checked 18039266625039 = true from checked_of_cells (cells := group19_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w883, some w3177, some w3, none, some w84, none, some w31341, some w7484, some w208, none, none,
  none, some w2, none, some w83, none, some w31342, none, some w207, none, none, none, some w25,
  none, some w322, none, none, none, some w32390, none, none, none, none, some w30377, none,
  some w265, none, none, some w461, none, none, none, none, none, some w30514, none, some w1059,
  none, none, none, none, none, none, none, none, none, none, none, some w3885,
  none, none, none, none, none, none, none, some w798, none, none, none, none,
  none, none, none, none, none, none, some w1511, some w32756, none, none, none, none,
  none, none, none, none, none, some w1779, none, none, none, none, none, none,
  none, none, none, none, none, some w25753, none, some w209, some w202, some w2251, some w27096, some w15163,
  some w1646, some w8641, none, none, some w25976, some w683, some w203, some w4774, some w27098, none, some w1621, some w3692,
  none, none, none, some w678, some w1120, some w4335, none, none, none, none, none, none,
  none, none, some w26447, some w26629, some w4788, some w1143, none, some w1588, none, none, none, none,
  none, some w26621, some w11379, some w27878, some w7948, some w29681, none, none, none, none, none, none,
  none, none, none, some w6954, none, none, none, none, none, none, none, some w27877,
  some w7400, some w29680, none, none, none, none, none, none, none, none, some w28238, some w7962,
  none, none, none, none, none, none, none, none, none, some w9371, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4751, some w5781, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24518, some w24990, none, none, none, none, none, none, none, none,
  none, some w25182
]
private def group19_pathWords46 : PathTable 10 := ⟨#[
  0, 182946387505, 233345423905, 298089816865, 0, 434991899425, 0, 580984711825, 654786837025,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 580984744210,
  0, 728118944530, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 696212997475, 0, 0, 0, 0, 370342467700, 0,
  517981943380, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  427921344325, 0, 591129700165, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700643308630, 0, 0, 0,
  0, 0, 0, 0, 591129699655, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982172280, 726155023480, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696110106505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9501440145, 0, 18630613537, 22675039009, 27186993697, 31228897937, 36311546401,
  40924177185, 45507434033, 0, 0, 14584088850, 18630611250, 22675038994, 27186991410, 31228930322,
  0, 40924177170, 45507434034, 0, 0, 0, 18630611235, 22675038739, 27186991395,
  0, 0, 0, 0, 0, 0, 0, 0, 23137982580,
  26745084020, 32364443220, 36945606228, 0, 43513312852, 0, 0, 0, 0,
  0, 26610337605, 32373871461, 36794754885, 41373886277, 45384689477, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 43513312342, 0, 0,
  0, 0, 0, 0, 0, 36794754375, 41373885767, 45384688967, 0,
  0, 0, 0, 0, 0, 0, 0, 38960256120, 43506881656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43543512969, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2269471521, 2557884961, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2436256888,
  2721469560, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741323657
]⟩

private def group19_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266628103, group19_pathWords46, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group19_pathWords46.checked 18039266628103 = true from checked_of_cells (cells := group19_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w1362, some w84, none, none, none, none, none, none,
  some w26, some w2, some w1361, some w83, none, some w1044, some w228, some w50, none, none, none, some w25,
  some w6536, some w322, none, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, some w461, none, none, none, none, none, some w31, some w833, some w694,
  none, some w5632, none, none, none, none, none, none, some w34, none, none, some w3885,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w340, some w202, some w2387, none, none,
  none, none, none, none, some w1478, some w359, some w203, some w2386, some w2444, some w10211, some w124, some w88,
  none, none, none, some w1463, some w1120, some w11313, some w2443, some w12988, some w123, some w93, none, none,
  none, none, some w563, some w82, none, none, none, some w1588, none, none, none, none,
  none, some w675, some w86, some w2339, some w1948, some w8595, none, none, none, none, none, none,
  some w1420, some w90, none, some w29226, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23710, none, none, some w1295,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686
]
private def group19_pathWords47 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 370567389985, 434991899425, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 370567389970, 434991899410, 0, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 370567389715, 434991899155, 0,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591147386725, 0, 700643309125, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700643308630, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18916942625, 22675039009, 26970006305, 0, 0,
  0, 0, 0, 0, 15729124370, 18916942610, 22675038994, 26970006290, 31763569202,
  36343749170, 40926265650, 45507564562, 0, 0, 0, 18916942355, 22675038739, 26970006035,
  31763569187, 36343749155, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 0, 0, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946711653, 41391572837, 43513312837, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 43790206790, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1447528723,
  0, 0, 2271559971, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477
]⟩

private def group19_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266632207, group19_pathWords47, 3, [2, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group19_pathWords47.checked 18039266632207 = true from checked_of_cells (cells := group19_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w84, none, none, none, none, none, none,
  some w26, some w2, none, some w83, none, some w1044, some w228, some w50, none, none, none, some w25,
  none, some w322, none, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  none, some w311, none, some w461, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w3001, none, some w3885,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w202, some w2251, none, none,
  none, none, none, none, none, some w683, some w203, some w4774, some w2444, some w913, some w124, some w88,
  none, none, none, some w678, some w1120, some w4335, some w2443, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, none, some w2296, some w928, some w1588, none, none, none, none,
  none, some w675, some w86, some w4164, some w1948, some w5289, none, none, none, none, none, none,
  some w725, some w90, some w9355, some w6954, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, some w1295,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9136
]
private def group19_pathWords48 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 434991899425, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147398230, 0, 700643308630, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 22675039009, 27186993697, 0, 0,
  0, 0, 0, 0, 0, 18630611250, 22675038994, 27186991410, 31763569202,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630611235, 22675038739, 27186991395,
  31763569187, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36945622612, 41391584852, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946712389, 41391572837, 43790206789, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41391584342, 43513312342, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 2271559971, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309100630
]⟩

private def group19_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266656783, group19_pathWords48, 3, [2, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group19_pathWords48.checked 18039266656783 = true from checked_of_cells (cells := group19_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, none, some w1044, some w228, some w50, none, none, none, some w25,
  none, none, none, some w1327, some w227, some w56, none, none, none, none, some w27, some w782,
  none, none, none, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w274, some w14, some w302, none, none,
  none, none, none, none, some w1477, some w273, some w15, some w303, some w2444, some w11404, some w124, some w88,
  none, none, none, some w1052, some w111, some w1121, some w2443, some w12981, some w123, some w93, none, none,
  none, none, some w1582, some w82, some w895, none, none, some w1588, none, none, none, none,
  none, some w400, some w86, none, none, some w1203, none, none, none, none, none, none,
  some w479, some w90, some w3166, some w6958, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9091, some w2799, none, none,
  none, none, none, some w2488, none, none, none, some w2800, none, none, none, none,
  none, some w5794, none, none, none, none, none, none, none, none, none, some w3521
]
private def group19_pathWords49 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 0, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 0, 0,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18648507169, 23211909921, 27238441761, 0, 0,
  0, 0, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 31763569202,
  36326971954, 40926265650, 45507564562, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  31763569187, 36326971939, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 32373940564, 0, 0, 43513312852, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 41391572342, 43790206806, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983069970, 1164413202, 0, 0,
  0, 0, 0, 2844218386, 0, 0, 0, 1164413203, 0,
  0, 0, 0, 0, 2844218387, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222740
]⟩

private def group19_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266886223, group19_pathWords49, 3, [1, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group19_pathWords49.checked 18039266886223 = true from checked_of_cells (cells := group19_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w1798, some w137, some w2033, none, none, none, none, none, none,
  some w26, some w1797, some w136, some w2032, none, some w1044, some w228, some w50, none, none, none, some w5316,
  some w744, some w5607, none, some w1327, some w227, some w56, none, none, none, none, some w27, some w782,
  none, none, none, some w461, none, none, none, none, none, some w31, some w833, some w6563,
  none, some w5632, none, none, none, none, none, none, some w34, some w906, none, some w32529,
  none, none, none, none, none, none, none, some w5900, none, none, none, none,
  none, none, none, none, none, none, some w5907, none, none, none, none, none,
  none, none, none, none, none, some w5914, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w274, some w14, some w302, none, none,
  none, none, none, none, some w1477, some w273, some w15, some w303, some w2444, some w11404, some w124, some w88,
  none, none, none, some w1052, some w111, some w1121, some w2443, some w12981, some w123, some w93, none, none,
  none, none, some w1582, some w82, none, none, none, some w1588, none, none, none, none,
  none, some w675, some w86, some w2339, some w28725, some w8595, none, none, none, none, none, none,
  some w1420, some w90, some w3166, some w29047, none, none, none, none, none, none, none, some w1552,
  some w15330, none, none, none, none, none, none, none, none, none, some w1745, some w15390,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, some w1295,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11134
]
private def group19_pathWords50 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 302116348705, 362514326305, 430965367585, 0, 0, 0,
  0, 0, 0, 251665994770, 302116348690, 362514326290, 430965367570, 0, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 302116348435, 362514326035, 430965367315, 0,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591147386485, 0, 700643309125, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 700643308870, 0, 0, 0,
  0, 0, 0, 0, 591147386455, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265161080, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637927305,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18648507169, 23211909921, 27238441761, 0, 0,
  0, 0, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 31763569202,
  36326971954, 40926265650, 45507564562, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  31763569187, 36326971939, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 0, 0, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946711653, 41391572597, 43513312837, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 41391572342, 43513312582, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572567, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789870456,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 2271559971, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309169478
]⟩

private def group19_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266894351, group19_pathWords50, 3, [2, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group19_pathWords50.checked 18039266894351 = true from checked_of_cells (cells := group19_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w845, none, some w1044, none, some w50, none, none, none, none,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w782,
  none, some w311, none, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4763, some w130, some w274, some w14, some w302, none, none,
  none, none, none, none, some w1477, some w273, some w15, some w303, some w2444, some w11404, some w124, some w88,
  none, none, none, some w678, none, some w3655, none, some w7910, some w123, some w93, none, none,
  none, none, some w1582, some w82, none, some w1820, some w928, some w1746, none, none, none, none,
  none, some w239, some w86, some w958, none, some w1203, none, none, none, none, none, none,
  some w232, some w90, some w3166, some w6958, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2799, none, some w312,
  none, some w894, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, some w11133, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6857
]
private def group19_pathWords51 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 581519383090,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 591147398740, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004609, 15729124673, 18648507169, 23211909921, 27238441761, 0, 0,
  0, 0, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 31763569202,
  36326971954, 40926265650, 45507564562, 0, 0, 0, 18630611235, 0, 27180632483,
  0, 36344961443, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 36946671188, 41391584852, 43781748308, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946712421, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391572342, 43790206806, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413202, 0, 1737073426,
  0, 2271559986, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 2309166932, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309166166
]⟩

private def group19_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827965455, group19_pathWords51, 3, [1, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group19_pathWords51.checked 17901827965455 = true from checked_of_cells (cells := group19_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w4636, none, none, none, none, none, none,
  some w26, some w2, none, some w477, some w1111, some w1044, some w228, some w50, none, none, none, some w25,
  none, some w4635, some w1556, some w1327, some w227, some w56, none, none, none, none, some w27, some w490,
  some w11686, some w19641, some w4424, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w15682, some w19849,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w25967, none, none, some w10155, none, none, some w11526, some w142,
  none, none, none, none, none, some w2287, none, none, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w15337, some w15372, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w29068, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17219, none, none, some w312,
  none, none, some w1615, some w14769, none, none, none, none, none, some w1385, none, none,
  some w611, some w17742, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w17639, some w12718, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25167
]
private def group19_pathWords52 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 444690740545, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 508217039410, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690732115, 508217039395,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690731860,
  508201441300, 581518403860, 654820221460, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662017677430, 696678193270, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 14335613346, 0, 0, 27792590130, 0,
  0, 41395058706, 45507564306, 0, 0, 0, 0, 0, 27180702243,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 41394903158, 43542386806, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43542542361, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 895977746, 0, 0, 1737073426,
  0, 0, 2557891346, 2740353042, 0, 0, 0, 0, 0,
  1737073171, 0, 0, 2557891603, 2719512147, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2551358294, 2843812694, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740353049
]⟩

private def group19_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039268459279, group19_pathWords52, 2, [1, 2, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group19_pathWords52.checked 18039268459279 = true from checked_of_cells (cells := group19_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, none, some w1111, some w1044, some w228, some w50, none, none, none, some w25,
  some w1589, none, some w1556, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  some w401, none, some w598, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  none, none, none, none, none, some w683, some w15, some w1618, some w2444, some w913, some w124, some w88,
  none, none, none, some w678, some w111, some w2287, some w2443, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, some w2890, some w1109, some w2449, some w1009, none, none, none, none,
  none, some w675, some w86, none, some w1057, some w1203, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2800, none, none, none, none,
  some w611, some w5513, none, none, none, none, none, none, none, none, some w6072, some w12644,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group19_pathWords53 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 508217039410, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 0, 508217039395,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 662265427540, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 0, 18630611250, 23211909906, 27180702258, 31763569202,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211909651, 27180702243,
  31763569187, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373872212, 36946712148, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 41391589221, 43790206821, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413203, 0,
  0, 0, 0, 2557891603, 2844221731, 0, 0, 0, 0,
  0, 0, 0, 0, 2586973780, 2719512148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group19_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039268460047, group19_pathWords53, 3, [2, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group19_pathWords53.checked 18039268460047 = true from checked_of_cells (cells := group19_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w137, none, none, none, none, none, none, none,
  some w26, some w2, some w136, none, some w1111, some w1044, some w228, some w50, none, none, none, some w25,
  some w744, none, some w1556, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  none, none, some w598, some w461, none, none, none, none, none, some w31, some w833, none,
  some w5910, some w5632, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w340, some w14, none, none, none,
  none, none, none, none, some w1478, some w359, some w15, some w1618, some w2444, some w10211, some w124, some w88,
  none, none, none, some w1463, some w111, some w2287, some w2443, some w12988, some w123, some w93, none, none,
  none, none, some w563, some w82, none, none, some w2449, some w1009, none, none, none, none,
  none, some w675, some w86, some w2339, some w8580, some w6173, none, none, none, none, none, none,
  some w1420, some w90, none, none, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11062, none, none, none,
  some w611, some w6087, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7280, some w24965, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12642
]
private def group19_pathWords54 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 362514326305, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 508217039410, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 362514326035, 0, 508217039395,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662265427540, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 662265427525, 700643309125, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18916942625, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15729124370, 18916942610, 23211909906, 27180702258, 31763569202,
  36343749170, 40926265650, 45507564562, 0, 0, 0, 18916942355, 23211909651, 27180702243,
  31763569187, 36343749155, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 0, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946711653, 41374217797, 43790136901, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1416071443,
  0, 0, 0, 2557891603, 2844222483, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586973285, 2719512133, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719246217
]⟩

private def group19_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039268467215, group19_pathWords54, 3, [2, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group19_pathWords54.checked 18039268467215 = true from checked_of_cells (cells := group19_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w84, none, none, none, none, none, none,
  some w26, some w2, some w13298, some w83, some w1111, some w1044, some w228, some w50, none, none, none, some w25,
  some w15532, some w322, some w1556, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  none, none, some w598, some w461, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, none, some w8729, some w3885,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w202, some w2251, none, none,
  none, none, none, none, none, some w683, some w203, some w4774, some w2444, some w913, some w124, some w88,
  none, none, none, some w678, some w1120, some w4335, some w2443, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, none, none, some w2449, some w1009, none, none, none, none,
  none, some w675, some w86, some w7373, some w10292, some w5289, none, none, none, none, none, none,
  some w725, some w90, some w18931, some w11572, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, none,
  some w611, some w8463, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w24964, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3517
]
private def group19_pathWords55 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 434991899425, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 371314956850, 434991899410, 508217039410, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371314956835, 434991899155, 508217039395,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662265427540, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265427030, 700643308630, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 22675039009, 27186993697, 0, 0,
  0, 0, 0, 0, 0, 18630611250, 22675038994, 27186991410, 31763569202,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630611235, 22675038739, 27186991395,
  31763569187, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 0, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36945610597, 41391589189, 43790206789, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41374217302, 43790136406, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 0, 2557891603, 2844213539, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2719511638, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736867209
]⟩

private def group19_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039268721167, group19_pathWords55, 3, [2, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group19_pathWords55.checked 18039268721167 = true from checked_of_cells (cells := group19_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w10398, some w1111, some w1044, some w228, some w50, none, none, none, some w25,
  none, some w11671, some w1556, some w1327, some w227, some w56, none, none, none, none, some w27, some w782,
  none, none, some w598, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w274, some w14, some w302, none, none,
  none, none, none, none, some w1477, some w273, some w15, some w303, some w2444, some w11404, some w124, some w88,
  none, none, none, some w1052, some w111, some w1121, some w2443, some w12981, some w123, some w93, none, none,
  none, none, some w1582, some w82, none, none, some w2449, some w1009, none, none, none, none,
  none, some w675, some w86, none, some w1057, some w1203, none, none, none, none, none, none,
  some w725, some w90, some w10293, some w6958, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2800, none, some w1385, none, none,
  none, none, none, none, none, none, none, some w5211
]
private def group19_pathWords56 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 443792529970, 508217039410, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 443792529955, 508217039395,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 662265427540, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18648507169, 23211909921, 27238441761, 0, 0,
  0, 0, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 31763569202,
  36326971954, 40926265650, 45507564562, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  31763569187, 36326971939, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 0, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 41391589221, 43790206821, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41391589206, 43790206806, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413203, 0,
  1737073171, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073172
]⟩

private def group19_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039268983311, group19_pathWords56, 3, [2, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group19_pathWords56.checked 18039268983311 = true from checked_of_cells (cells := group19_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w4835, none, none, some w853, some w1733, none, some w13, none, none,
  none, some w9413, none, none, none, some w3308, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w1495, none, none, none, none, some w77, some w490,
  none, none, some w215, some w10459, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w6579, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w1282, some w1761, some w10169, some w11413,
  some w80, some w141, none, none, some w1898, some w10117, some w12822, none, some w10172, some w11412, some w85, some w142,
  none, none, none, some w678, some w111, none, none, none, none, some w11552, none, none,
  none, none, some w2593, some w168, some w1322, none, some w5277, some w1130, none, none, none, none,
  none, some w752, some w169, none, some w1160, some w6525, none, none, none, none, none, none,
  some w862, some w174, none, some w8594, none, none, none, none, none, none, none, some w1053,
  some w167, some w29043, none, none, none, none, none, none, none, none, some w1129, some w6180,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24025, some w250, none, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24339, none, some w14803, none, none, none, none, none, none,
  none, none, none, some w6864
]
private def group19_pathWords57 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 289213553185, 0, 0, 508219136545, 581519485585, 0,
  728121033505, 0, 0, 0, 298089388450, 0, 0, 0, 581519481250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 0, 661982312020, 696213005620, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696212735335, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909681, 27182799393, 31762979361, 36344900241,
  40926266145, 45507564321, 0, 0, 14049315090, 18075846930, 23211481506, 0, 31763695890,
  36344895906, 40926266130, 45507564306, 0, 0, 0, 18630611235, 23211909651, 0,
  0, 0, 0, 43513312851, 0, 0, 0, 0, 23211872820,
  27793170740, 32373871444, 0, 38960395860, 43507021396, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 0, 41373894501, 45384697701, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 43513295958, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 43513296231, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 45384685176,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985230993,
  2271560481, 0, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2299671911, 0, 2836542823,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719176312
]⟩

private def group19_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764396843815, group19_pathWords57, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group19_pathWords57.checked 17764396843815 = true from checked_of_cells (cells := group19_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, some w3722, none, none, none,
  some w26, some w2, some w730, none, some w13339, some w1044, some w354, some w50, none, none, none, some w25,
  some w1589, none, some w4197, some w1327, some w3319, some w56, none, none, none, none, some w27, none,
  some w401, none, some w215, some w3203, none, none, none, none, none, some w31, none, none,
  some w9483, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w3437, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w11754, none, none, none, none, none, none,
  none, none, none, none, none, some w4982, some w130, some w1318, some w14, none, none, none,
  some w2344, some w5575, none, none, none, some w683, some w15, some w14999, some w11358, some w913, some w124, some w771,
  none, none, none, some w678, some w111, some w4773, some w2443, some w881, some w123, some w93, none, none,
  none, none, some w4140, some w82, some w9262, some w1109, some w9349, some w8632, none, none, none, none,
  none, some w4775, some w86, none, some w7960, some w9372, none, none, none, none, none, none,
  some w4582, some w90, some w4365, some w679, none, none, none, none, none, none, none, some w4790,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w13193, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w611, some w5513, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17750
]
private def group19_pathWords58 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 662021039425,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 508217099170, 581519383090,
  662372242450, 728121033010, 0, 0, 0, 298089816595, 361154255395, 0, 508216650115,
  581519383075, 661983160195, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 661982312020, 726155163220, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662021038405, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653810287975, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696731980825,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11333494081, 15729124673, 18630588961, 23211909921, 0, 0, 0,
  41398265153, 43545748801, 0, 0, 0, 18630611250, 23211909906, 27180762018, 31763568690,
  36344959906, 40926265650, 43896951826, 0, 0, 0, 18630611235, 23211909651, 27180312963,
  31763569187, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211516436,
  27793175060, 32273208916, 36946712148, 41376314900, 45503092308, 0, 0, 0, 0,
  0, 27786879301, 32373940549, 0, 41398264133, 43545747781, 0, 0, 0,
  0, 0, 0, 32273208406, 36946711638, 40863142998, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 35334997351, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951833, 0, 0, 0, 0, 0, 0, 0, 0,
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
  0, 2721609241
]⟩

private def group19_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039274751503, group19_pathWords58, 3, [2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group19_pathWords58.checked 18039274751503 = true from checked_of_cells (cells := group19_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w1363, some w1328, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, some w3010, none, none, none, some w25,
  none, none, none, some w2694, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w215, some w3203, none, none, none, none, none, some w4, none, none,
  none, some w11765, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w2133, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w1318, some w14, some w2747, some w6119, some w1375,
  some w79, some w283, none, none, some w1268, some w683, some w15, none, none, none, some w4361, none,
  none, none, none, some w678, some w111, none, some w7342, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w4583, some w266, some w5277, some w11595, none, none, none, none,
  none, some w1479, some w21, none, some w11461, some w6525, none, none, none, none, none, none,
  some w1502, some w23, none, some w192, none, none, none, none, none, none, none, some w1467,
  some w170, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24519, some w11210,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25214
]
private def group19_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508218218545, 581519424145, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 726177113410, 0, 0, 0, 298089816595, 0, 0, 0,
  581519452435, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 661982312020, 726155163220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 726177112645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630588961, 23211909921, 27181881393, 31763609745, 36344965681,
  40926265905, 43896951841, 0, 0, 13313205570, 18630611250, 23211909906, 0, 0,
  0, 38982346050, 0, 0, 0, 0, 18630611235, 23211909651, 0,
  31763638547, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 32364504660, 36946650708, 38960395860, 45386069540, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 38982345285, 45384697701, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 40853718375, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2436396580, 2836604500, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743558681
]⟩

private def group19_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039274752535, group19_pathWords59, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group19_pathWords59.checked 18039274752535 = true from checked_of_cells (cells := group19_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w30321, none, some w853, some w1733, none, some w13, none, none,
  none, some w9413, none, none, none, some w3308, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w1495, none, none, none, none, some w77, none,
  some w31021, none, some w215, some w3203, none, none, none, none, none, some w66, none, some w11705,
  none, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w6579, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, none, some w209, some w1282, some w1761, some w3980, some w15222,
  some w80, some w8634, none, none, some w1898, some w683, some w26383, none, some w10172, none, some w85, some w204,
  none, none, none, some w678, some w111, none, some w12935, none, none, none, none, none,
  none, none, some w2593, some w168, some w4583, some w11408, some w5277, some w1196, none, none, none, none,
  none, some w3393, some w169, none, some w1182, some w2128, none, none, none, none, none, none,
  some w3400, some w174, none, some w8594, none, none, none, none, none, none, none, some w2811,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w2761, some w29686,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w17448, none, none, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1788, none, none, some w2875,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2285
]
private def group19_pathWords60 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 361724521105, 0, 508219136545, 581519485585, 0,
  728121033505, 0, 0, 0, 298089388450, 0, 0, 0, 581519481250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  516228261460, 0, 661982312020, 726155163220, 0, 0, 0, 0, 0,
  444690731845, 0, 581475832645, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696212735335, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 0, 18630613537, 23211909681, 27182799393, 31763671697, 36945941553,
  40926266145, 45503239713, 0, 0, 14049315090, 18630611250, 22600583010, 0, 31763695890,
  0, 40926266130, 45507564594, 0, 0, 0, 18630611235, 23211909651, 0,
  32364455235, 0, 0, 0, 0, 0, 0, 0, 23211872820,
  27793170740, 32364504660, 36342239540, 38960395860, 45507551540, 0, 0, 0, 0,
  0, 27792581445, 32373871429, 0, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32364442710, 36945605718, 0, 43513295958, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 45384881208,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 2016695841,
  0, 0, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023366964, 0, 0, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843939431
]⟩

private def group19_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764396845607, group19_pathWords60, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group19_pathWords60.checked 17764396845607 = true from checked_of_cells (cells := group19_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, none, some w59, some w1328, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, some w3010, none, none, none, some w25,
  none, none, none, some w2694, none, some w0, none, none, none, none, some w7, none,
  some w265, none, some w215, some w3203, none, none, none, none, none, some w4, none, some w4644,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w2133, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w1318, some w14, some w2747, some w6119, some w188,
  some w79, some w1404, none, none, some w1268, some w683, some w15, none, some w6468, none, some w4361, none,
  none, none, none, some w678, some w111, none, some w7342, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w4788, some w5264, some w5277, some w165, none, none, none, none,
  none, some w1479, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w1502, some w23, none, some w192, none, none, none, none, none, none, none, some w1467,
  some w170, some w1347, none, none, none, none, none, none, none, none, some w1505, some w11594,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w2528, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14772
]
private def group19_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 0, 517983327265, 581519424145, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 726177113410, 0, 0, 0, 298089816595, 0, 0, 0,
  581519452435, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 0, 661982312020, 726155163220, 0, 0, 0, 0, 0,
  444690797125, 0, 581492609605, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630588961, 23211909921, 27181881393, 31763609745, 36946990113,
  40926265905, 45503370273, 0, 0, 13313205570, 18630611250, 23211909906, 0, 32364520770,
  0, 38982346050, 0, 0, 0, 0, 18630611235, 23211909651, 0,
  31763638547, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 32364443220, 36343288100, 38960395860, 45507555620, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 40853718375, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 45384750648,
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
  0, 2741322265
]⟩

private def group19_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039274754583, group19_pathWords61, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group19_pathWords61.checked 18039274754583 = true from checked_of_cells (cells := group19_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w704, none, some w853, some w1733, none, some w13, none, none,
  none, some w9413, none, none, none, some w3308, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w1495, none, none, none, none, some w77, none,
  some w265, none, some w215, some w3203, none, none, none, none, none, some w66, none, none,
  none, some w8742, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w6579, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, none, some w18089, some w1282, some w1761, some w3980, none,
  some w80, some w449, none, none, some w1898, some w683, some w11293, none, some w10172, none, some w85, some w204,
  none, none, none, some w678, some w111, none, none, none, none, none, none, none,
  none, none, some w2593, some w168, some w4788, some w1143, some w5277, some w10310, none, none, none, none,
  none, some w3393, some w169, none, some w1160, some w6525, none, none, none, none, none, none,
  some w3400, some w174, none, some w8594, none, none, none, none, none, none, none, some w2811,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w2761, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w23998, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1788, none, none, some w11208,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w24970
]
private def group19_pathWords62 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 361691126305, 0, 508219136545, 581519485585, 0,
  728121033505, 0, 0, 0, 298089388450, 0, 0, 0, 581519481250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 661982312020, 726155163220, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 696213005125, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696212735335, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 0, 18626419233, 23211909681, 27182799393, 31763671697, 0,
  40926266145, 45507564593, 0, 0, 14049315090, 18630611250, 22605695250, 0, 31763695890,
  0, 40926266130, 45507564594, 0, 0, 0, 18630611235, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211872820,
  27793170740, 32364443220, 36945606228, 38960395860, 43513312820, 0, 0, 0, 0,
  0, 27792581445, 32373871429, 0, 41373894501, 45384697701, 0, 0, 0,
  0, 0, 0, 32364442710, 36945605718, 0, 43513295958, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 1983420961,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023366964, 0, 0, 2836543060, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2719581031
]⟩

private def group19_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764396847655, group19_pathWords62, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group19_pathWords62.checked 17764396847655 = true from checked_of_cells (cells := group19_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, some w3722, none, none, none,
  some w26, some w2, none, some w845, some w13339, some w1044, some w354, some w50, none, none, none, some w25,
  none, some w1527, some w4197, some w1327, some w3319, some w56, none, none, none, none, some w27, none,
  none, some w311, some w8057, some w2622, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w13419, none,
  none, none, none, none, none, none, none, some w39, some w3437, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w11754, none, none, none, none, none, none,
  none, none, none, none, none, some w4982, some w130, some w1318, some w14, none, none, none,
  some w2344, some w5575, none, none, none, some w683, some w15, some w14997, some w11358, some w913, some w124, some w771,
  none, none, none, some w678, some w111, some w4773, some w2443, some w881, some w123, some w93, none, none,
  none, none, some w4140, some w82, none, some w7899, some w3999, some w5873, none, none, none, none,
  none, some w4775, some w86, some w958, some w18937, some w10358, none, none, none, none, none, none,
  some w4582, some w90, some w4365, some w679, none, none, none, none, none, none, none, some w4790,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w13193, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, some w14578, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5773, none, some w3515, none, none, none, none, none,
  none, none, none, none, some w4548
]
private def group19_pathWords63 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 662021039425,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 508217099170, 581519383090,
  662372242450, 728121033010, 0, 0, 0, 298089816595, 0, 434890119715, 508216650115,
  581519383075, 661983160195, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 653810300500, 728049481300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662021018710, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653810287975, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696731980825,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11333494081, 15729124673, 18630588961, 23211909921, 0, 0, 0,
  41398265153, 43545748801, 0, 0, 0, 18630611250, 23211909906, 27180630946, 31763568690,
  36344959906, 40926265650, 43896951826, 0, 0, 0, 18630611235, 23211909651, 27180312963,
  31763569187, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211516436,
  27793175060, 0, 35335009876, 40854713940, 45503051348, 0, 0, 0, 0,
  0, 27786879301, 32373940549, 36946712421, 41376313669, 45503092581, 0, 0, 0,
  0, 0, 0, 32273208406, 36946711638, 40863142998, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 35334997351, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951833, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 1985223043, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016547926, 0, 2553418838, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2585871719
]⟩

private def group19_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039274783247, group19_pathWords63, 3, [2, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 44
  validPaths := (show group19_pathWords63.checked 18039274783247 = true from checked_of_cells (cells := group19_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch67 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group19_seed0, group19_seed1, group19_seed2, group19_seed3, group19_seed4, group19_seed5, group19_seed6, group19_seed7, group19_seed8, group19_seed9, group19_seed10, group19_seed11, group19_seed12, group19_seed13, group19_seed14, group19_seed15, group19_seed16, group19_seed17, group19_seed18, group19_seed19, group19_seed20, group19_seed21, group19_seed22, group19_seed23, group19_seed24, group19_seed25, group19_seed26, group19_seed27, group19_seed28, group19_seed29, group19_seed30, group19_seed31, group19_seed32, group19_seed33, group19_seed34, group19_seed35, group19_seed36, group19_seed37, group19_seed38, group19_seed39, group19_seed40, group19_seed41, group19_seed42, group19_seed43, group19_seed44, group19_seed45, group19_seed46, group19_seed47, group19_seed48, group19_seed49, group19_seed50, group19_seed51, group19_seed52, group19_seed53, group19_seed54, group19_seed55, group19_seed56, group19_seed57, group19_seed58, group19_seed59, group19_seed60, group19_seed61, group19_seed62, group19_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group20_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w1363, some w1328, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, some w3010, none, none, none, some w25,
  none, none, none, some w2694, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w215, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w10472,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w2133, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w1318, some w14, some w2747, some w6119, some w1375,
  some w79, some w283, none, none, some w1268, some w683, some w15, none, none, none, some w4361, none,
  none, none, none, some w18090, some w111, some w6110, some w7342, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, none, some w7914, some w1766, some w8616, none, none, none, none,
  none, some w1479, some w21, some w284, some w1160, some w15439, none, none, none, none, none, none,
  some w1502, some w23, some w13067, some w192, none, none, none, none, none, none, none, some w1467,
  some w170, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9130, some w24514, some w17872,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12593, some w427, none, none, none, none, none, none, none, none,
  none, some w4757
]
private def group20_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 508218218545, 581519424145, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 726177113410, 0, 0, 0, 298089816595, 0, 0, 0,
  581519452435, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 661982312020, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 726177096790, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630588961, 23211909921, 27181881393, 31763609745, 36344965681,
  40926265905, 43896951841, 0, 0, 13313205570, 18630611250, 23211909906, 0, 0,
  0, 38982346050, 0, 0, 0, 0, 18630224147, 23211909651, 27181680915,
  31763638547, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 0, 36795741780, 40853730900, 45385676372, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36946650981, 41373894501, 45386068549, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 38982329430, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 40853718375, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2199025236, 2436003412, 2836629284, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2435077752,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2722457481
]⟩

private def group20_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039274816023, group20_pathWords0, 3, [3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group20_pathWords0.checked 18039274816023 = true from checked_of_cells (cells := group20_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w994, some w853, some w1733, some w110, some w13, none, none,
  none, some w2, none, none, none, some w1559, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w1495, none, none, none, none, some w77, none,
  none, some w426, some w215, some w19846, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w7498,
  none, none, none, none, none, none, none, some w81, none, some w6579, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, none, some w1318, some w14, some w1761, some w3980, some w526,
  some w80, some w449, none, none, some w1898, some w18091, some w15, some w11317, some w10172, none, some w85, some w204,
  none, none, none, some w678, some w111, none, none, none, none, none, none, none,
  none, none, some w2593, some w168, none, some w9298, some w1226, some w9390, none, none, none, none,
  none, some w3393, some w169, some w1218, some w1160, some w11551, none, none, none, none, none, none,
  some w3400, some w174, none, some w8594, none, none, none, none, none, none, none, some w2811,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w2761, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24348, some w17597, some w12645,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10023, some w1595, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group20_pathWords1 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434923674145, 508219136545, 581519485585, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519517970,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 661982312020, 696212747860, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696212993110, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696212735335, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 0, 18630588961, 23211909921, 27182799393, 31763671697, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315090, 18630281490, 23211909906, 27182729490, 31763695890,
  0, 40926266130, 45507564594, 0, 0, 0, 18630611235, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211872820,
  27793170740, 0, 36794758740, 41373890132, 45384693332, 0, 0, 0, 0,
  0, 27792581445, 32373871429, 36945606501, 41373894501, 43513312069, 0, 0, 0,
  0, 0, 0, 32364442710, 36945605718, 0, 43513295958, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2299754068, 2435020372, 2719582004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2436126328,
  2721339000, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group20_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039274881575, group20_pathWords1, 3, [3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group20_pathWords1.checked 18039274881575 = true from checked_of_cells (cells := group20_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w1328, some w614, some w11, none, none,
  none, some w2, none, some w83, none, none, none, some w1103, none, none, none, some w25,
  none, some w322, none, some w2694, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w461, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, none, none, some w3885,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w209, some w202, some w2251, some w2539, some w1375,
  some w79, some w41, none, none, some w1268, some w683, some w203, some w4774, none, none, none, none,
  none, none, none, some w678, some w1120, some w4335, some w7342, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, none, none, none, some w1588, none, none, none, none,
  none, some w1479, some w21, some w9299, some w896, some w5289, none, none, none, none, none, none,
  some w1502, some w23, none, some w6954, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w751, some w193, some w3818, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867, some w9173, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group20_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 581519424145, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 700507972930, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  581519452435, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700643308630, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630613537, 22675039009, 27186993697, 31763610257, 36344965681,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 22675038994, 27186991410, 0,
  0, 0, 0, 0, 0, 0, 18630611235, 22675038739, 27186991395,
  31763638547, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 0, 0, 0, 43513312852, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36795729765, 41390589797, 43790206789, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 43513312342, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560241, 2557891617, 2844213809, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864,
  2836604024, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group20_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266624023, group20_pathWords2, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group20_pathWords2.checked 18039266624023 = true from checked_of_cells (cells := group20_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w132, some w1328, none, some w13, none, none,
  none, some w2, some w10386, none, some w131, some w1559, none, some w12, none, none, none, none,
  some w5881, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w461, none, none, none, none, none, some w4, none, none,
  some w196, some w7505, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w3445, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, some w1739, some w139, some w14, some w245, some w1344, some w18622,
  some w80, some w41, none, none, some w1898, some w683, some w15, some w258, some w4151, none, some w85, some w204,
  none, none, none, some w678, some w9219, some w8493, some w5540, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, none, none, none, some w1746, none, none, none, none,
  none, some w1479, some w21, none, some w11459, some w734, none, none, none, none, none, none,
  some w1502, some w23, some w882, some w5581, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w14581, none, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group20_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 508224447265, 581519424145, 0,
  728121033505, 0, 0, 0, 298089816850, 371384887570, 0, 508224447250, 581519517970,
  0, 728121033490, 0, 0, 0, 0, 371384785315, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726170634085, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700643296615, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 13494548625, 18630613553, 23211909921, 27188110113, 31764027953, 36344969873,
  40926266145, 45507564577, 0, 0, 14049315090, 18630611250, 23211909906, 27188110098, 31763704082,
  0, 40926266130, 45507564594, 0, 0, 0, 18630611235, 23211872835, 27787401635,
  31764025635, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 0, 0, 0, 43781748308, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 38975866725, 43774150501, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 41390590070, 43790206038, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985251602, 0, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group20_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901844185655, group20_pathWords3, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group20_pathWords3.checked 17901844185655 = true from checked_of_cells (cells := group20_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w132, none, none, none, none, none,
  some w26, some w2, some w9418, none, some w131, some w1044, some w228, some w50, none, none, none, some w25,
  some w13301, none, some w921, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  none, none, some w598, some w461, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w5359, some w3445, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, some w245, some w3061, none,
  none, none, none, none, none, some w683, some w15, some w258, some w7343, some w913, some w124, some w88,
  none, none, none, some w678, some w111, some w1373, some w5540, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, none, none, some w2449, some w1009, none, none, none, none,
  none, some w675, some w86, none, some w1057, some w1542, none, none, none, none, none, none,
  some w725, some w90, some w5283, some w5581, none, none, none, none, none, none, none, some w781,
  some w113, some w8604, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24032, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4548
]
private def group20_pathWords4 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 371384752690, 0, 508224447250, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371384752675, 0, 508224446995,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662265427540, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265415015, 700643296615, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27188110113, 31764027937, 0,
  0, 0, 0, 0, 0, 18630611250, 23211909906, 27188110098, 31764025650,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211909651, 27188109843,
  31764025635, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 0, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 41391589221, 43789879141, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41391588438, 43790206038, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43790124391, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1985251603, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2585871719
]⟩

private def group20_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039285236239, group20_pathWords4, 3, [2, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group20_pathWords4.checked 18039285236239 = true from checked_of_cells (cells := group20_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells5 : List (Option (WordWitness 10)) := [
  none, none, some w30156, some w697, none, none, some w8029, none, some w13420, some w11, none, none,
  none, some w9413, none, none, some w30919, none, none, some w3010, none, none, none, some w25,
  some w30420, none, some w921, some w2694, none, some w0, none, none, none, none, some w30418, none,
  none, none, some w215, some w3203, none, none, none, none, none, some w30696, none, none,
  none, some w7505, none, none, none, none, none, none, some w31020, none, none, none,
  none, none, none, none, none, none, none, some w31252, some w4861, some w53, none, none,
  none, none, none, none, none, none, none, some w794, none, none, none, none,
  none, none, none, none, none, some w32413, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w209, some w1282, some w11319, some w3061, some w27777,
  some w79, some w41, none, none, some w1268, some w683, some w12822, some w26731, some w7343, none, some w4361, none,
  none, none, none, some w678, some w111, some w1373, some w7342, none, some w16, some w92, none, none,
  none, none, some w1320, some w26850, none, none, some w5277, some w1130, none, none, none, none,
  none, some w1479, some w27303, none, some w1160, some w6525, none, none, none, none, none, none,
  some w1502, some w27543, some w6151, some w192, none, none, none, none, none, none, none, some w1467,
  some w170, some w1347, none, none, none, none, none, none, none, none, some w1505, some w29685,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2800, some w9982, none, none, none,
  none, some w17753, none, none, none, none, some w1990, none, none, none, none, some w6865,
  none, none, none, none, none, none, none, none, none, some w1194
]
private def group20_pathWords5 : PathTable 10 := ⟨#[
  0, 0, 242503395985, 298089816625, 0, 0, 508224447025, 0, 662034610225,
  728121033265, 0, 0, 0, 298089388450, 0, 0, 508224018850, 0,
  0, 726177113410, 0, 0, 0, 298089816595, 371384822035, 0, 508224446995,
  581519452435, 0, 728121033235, 0, 0, 0, 0, 371383704100, 0,
  0, 0, 661982312020, 726155163220, 0, 0, 0, 0, 0,
  444581126725, 0, 0, 0, 726170634085, 0, 0, 0, 0,
  0, 0, 516228260950, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 563070780775, 661982299495, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696949113625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630613537, 23211909681, 27188109873, 31764027937, 36344965777,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211481506, 27187681698, 31764025650,
  0, 38982346050, 0, 0, 0, 0, 18630611235, 23211909651, 27188109843,
  31763638547, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27786320420, 0, 0, 38960395860, 43507021396, 0, 0, 0, 0,
  0, 27792585285, 32264266309, 0, 41373894501, 45384697701, 0, 0, 0,
  0, 0, 0, 32364504150, 35191923798, 41373893718, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 40853718375, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 45384750712,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413203, 1450721811,
  0, 0, 0, 0, 2722457475, 0, 0, 0, 0,
  1450717476, 0, 0, 0, 0, 2721609300, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2843939397
]⟩

private def group20_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764413620759, group20_pathWords5, 3, [2, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group20_pathWords5.checked 17764413620759 = true from checked_of_cells (cells := group20_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w19412, none, some w132, some w1733, some w110, some w13, none, none,
  none, some w2, some w10386, none, some w131, some w1559, none, some w12, none, none, none, some w25,
  none, none, some w921, none, none, some w1495, none, none, none, none, some w77, none,
  none, none, some w215, some w3203, none, none, none, none, none, some w66, none, none,
  some w1910, some w15734, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w4861, some w6579, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, none, some w1318, some w14, some w245, some w10173, some w526,
  some w80, some w449, none, none, some w1898, some w683, some w15, some w258, some w10172, none, some w85, some w204,
  none, none, none, some w678, some w111, some w1373, some w5540, none, none, none, none, none,
  none, none, some w2593, some w168, none, none, some w5277, some w1130, none, none, none, none,
  none, some w3393, some w169, none, some w1160, some w6525, none, none, none, none, none, none,
  some w3400, some w174, some w6151, some w8594, none, none, none, none, none, none, none, some w2811,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w2761, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11126, some w24509, some w2588, none, none, none, none, none, none,
  none, none, some w10023, some w1595, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group20_pathWords6 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371384855185, 0, 508224447265, 581519485585, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 371384887570, 0, 508224447250, 581519517970,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 661982312020, 726155163220, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 661982054245, 726154905445, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982299495, 696212735335, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 0, 18630588961, 23211909921, 27188110113, 31764003361, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315090, 18630611250, 23211909906, 27188110098, 31763695890,
  0, 40926266130, 45507564594, 0, 0, 0, 18630611235, 23211909651, 27188109843,
  31764025635, 0, 0, 0, 0, 0, 0, 0, 23211872820,
  27793170740, 0, 0, 38960395860, 43507021396, 0, 0, 0, 0,
  0, 27792581445, 32373871429, 0, 41373894501, 45384697701, 0, 0, 0,
  0, 0, 0, 32364442710, 36945605718, 41373893718, 43513295958, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2299741543, 2435007847, 2719171943,
  0, 0, 0, 0, 0, 0, 0, 0, 2436126328,
  2721339000, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group20_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039291527719, group20_pathWords6, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group20_pathWords6.checked 18039291527719 = true from checked_of_cells (cells := group20_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w11675, none, some w1044, some w228, some w50, none, none, none, some w25,
  none, some w11674, none, some w1327, some w227, some w56, none, none, none, none, some w27, some w344,
  some w699, none, none, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w275, none,
  none, none, none, none, some w436, some w683, some w15, some w26862, some w289, some w10213, some w124, some w88,
  none, none, none, some w678, some w111, some w26861, some w1158, some w9289, some w123, some w93, none, none,
  none, none, some w563, some w986, some w3662, none, none, some w1588, none, none, none, none,
  none, some w400, some w86, none, none, some w1203, none, none, none, none, none, none,
  some w479, some w90, some w4371, some w2081, none, none, none, none, none, none, none, some w662,
  some w113, some w10325, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3644, none, none, none,
  none, none, some w398, some w1641, none, none, none, none, none, none, none, none,
  some w611, some w2166, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group20_pathWords7 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444617300530, 0, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444617300515, 0,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  508292641300, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 31768290081, 0,
  0, 0, 0, 0, 15729124626, 18630611250, 23211909906, 27788417586, 31768290066,
  36344797746, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211909651, 27788417571,
  31768289811, 36344797731, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27256304148, 31768289812, 0, 0, 43513312852, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 41391577206, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 43790206311, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983061522, 0, 0, 0,
  0, 0, 2557891602, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891603, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group20_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039299916367, group20_pathWords7, 3, [1, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group20_pathWords7.checked 18039299916367 = true from checked_of_cells (cells := group20_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, some w11675, some w9435, some w1044, some w228, some w50, none, none, none, some w25,
  some w1589, some w11674, some w13337, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  some w699, none, some w8073, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w275, none,
  none, none, none, none, none, some w683, some w15, some w8482, some w289, some w913, some w124, some w88,
  none, none, none, some w678, some w111, some w11308, some w1158, some w881, some w123, some w93, none, none,
  none, none, some w563, some w986, some w3662, some w1109, some w11500, some w1588, none, none, none, none,
  none, some w675, some w86, none, some w11517, some w1203, none, none, none, none, none, none,
  some w725, some w90, some w4811, some w2081, none, none, none, none, none, none, none, some w781,
  some w113, some w10325, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4748, none, none, none, none,
  none, some w5511, none, none, none, none, none, none, none, none, none, some w24961
]
private def group20_pathWords8 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 444617300530, 507147491890, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 444617300515, 507147491875,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662265296980, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 31768290081, 0,
  0, 0, 0, 0, 0, 18630611250, 23211909906, 26111154738, 31768290066,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211909651, 26111154723,
  31768289811, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27256304148, 31768289812, 36946712148, 41374087252, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 41391581061, 43790206821, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41373948022, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43790206311, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1166647827, 0,
  0, 0, 0, 0, 2844082467, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2719381588
]⟩

private def group20_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039299917327, group20_pathWords8, 3, [2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group20_pathWords8.checked 18039299917327 = true from checked_of_cells (cells := group20_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w383, none, some w387, none, none, none, none, none, none,
  some w26, some w382, none, some w386, none, some w1044, some w228, some w50, none, none, none, some w1219,
  none, some w1350, none, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  some w699, none, none, some w461, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, none, some w5356, some w3885,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w5355, none, none, none, none, none,
  none, none, none, none, none, some w5631, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w9211, some w202, some w10149, some w2254, none,
  none, none, none, none, none, some w18137, some w203, some w18319, some w2253, some w913, some w124, some w88,
  none, none, none, some w18136, some w1120, some w18318, some w6912, some w881, some w123, some w93, none, none,
  none, none, some w563, some w986, some w3662, none, none, some w1588, none, none, none, none,
  none, some w675, some w86, some w7373, some w1948, some w5289, none, none, none, none, none, none,
  some w725, some w90, some w15315, some w6954, none, none, none, none, none, none, none, some w781,
  some w113, some w19091, none, none, none, none, none, none, none, none, some w18925, some w7974,
  none, none, none, none, none, none, none, none, none, some w19040, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8395, none, none,
  some w611, some w5511, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w24955, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group20_pathWords9 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 306646197025, 0, 443548279585, 0, 0, 0,
  0, 0, 0, 251665994770, 306646197010, 0, 443548279570, 0, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 306646196755, 0, 443548279315, 0,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265165910, 700643308630, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265165400, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637996425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 19165387297, 22675039009, 27721767457, 31231419169, 0,
  0, 0, 0, 0, 0, 19165385010, 22675038994, 27721765170, 31231419154,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 19165384995, 22675038739, 27721765155,
  31231418899, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27256304148, 31768289812, 0, 0, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36945610597, 41391572837, 43790206789, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41373956182, 43513312342, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43790206279, 0,
  0, 0, 0, 0, 0, 0, 0, 41373955672, 43789874776,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43508000137, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1703518739, 0, 0, 2557891603, 2844082467, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2719250518, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group20_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039300178447, group20_pathWords9, 3, [2, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group20_pathWords9.checked 18039300178447 = true from checked_of_cells (cells := group20_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w11675, some w1111, some w1044, some w228, some w50, none, none, none, some w25,
  none, some w11674, some w1556, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  some w699, none, some w598, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w275, none,
  none, none, none, none, none, some w683, some w15, some w1618, some w289, some w913, some w124, some w88,
  none, none, none, some w678, some w111, some w2287, some w1158, some w881, some w123, some w93, none, none,
  none, none, some w563, some w986, some w3662, none, some w2449, some w1009, none, none, none, none,
  none, some w675, some w86, none, some w1057, some w1203, none, none, none, none, none, none,
  some w725, some w90, some w4811, some w2081, none, none, none, none, none, none, none, some w781,
  some w113, some w10325, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4748, none, none, none, none,
  some w611, some w5511, none, none, none, none, none, none, none, none, some w17706, some w12644,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group20_pathWords10 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444617300530, 508217039410, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444617300515, 508217039395,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662265427540, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 31768290081, 0,
  0, 0, 0, 0, 0, 18630611250, 23211909906, 27180702258, 31768290066,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211909651, 27180702243,
  31768289811, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27256304148, 31768289812, 0, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 41391589221, 43790206821, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41373948022, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43790206311, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1166647827, 0,
  0, 0, 0, 2557891603, 2844082467, 0, 0, 0, 0,
  0, 0, 0, 0, 2586974292, 2719512148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group20_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039302013455, group20_pathWords10, 3, [2, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group20_pathWords10.checked 18039302013455 = true from checked_of_cells (cells := group20_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w11676, none, some w1328, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, some w25,
  none, some w30715, none, some w2694, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w461, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w7504,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w209, some w14, some w9233, some w275, some w1375,
  some w79, some w41, none, none, some w1268, some w683, some w15, none, some w289, none, none, none,
  none, none, none, some w678, some w111, none, some w1158, none, some w16, some w92, none, none,
  none, none, some w1320, some w406, some w8508, none, none, some w1588, none, none, none, none,
  none, some w1479, some w21, none, none, some w1203, none, none, none, none, none, none,
  some w1502, some w23, some w10255, some w1069, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w751, some w193, some w3267, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3811, some w11209, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group20_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617341585, 0, 581519424145, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 298089816595, 0, 444617369875, 0,
  581519452435, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726170622070, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630613537, 23211909921, 27788585521, 31768290081, 36344965681,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 0, 31768290066,
  0, 0, 0, 0, 0, 0, 18630611235, 23211909651, 0,
  31768289811, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27256303908, 31768253220, 0, 0, 43513312852, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 38975854710, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560241, 2557891617, 2844082737, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911832,
  2836603992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group20_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039299916311, group20_pathWords11, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group20_pathWords11.checked 18039299916311 = true from checked_of_cells (cells := group20_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, some w10415, some w1044, some w228, some w50, none, none, none, some w25,
  none, none, some w11694, some w1327, some w227, some w56, none, none, none, none, some w27, some w344,
  some w8030, none, none, some w461, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1570, none, none, none, some w2444, some w11401, some w124, none,
  none, none, none, none, none, none, some w2443, some w12975, some w123, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w1576, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9961, none, none, none,
  some w2427, some w894, some w398, none, none, none, none, none, none, none, some w6052, some w1295,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17566, some w6071, none, none, none, none, none, none, none,
  none, none, some w24803
]
private def group20_pathWords12 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 517094873650, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 0, 517094873635,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  509115310420, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729054738, 0, 0, 0, 31763569202,
  36058536498, 40926265650, 0, 0, 0, 0, 0, 0, 0,
  31763569187, 36058536483, 40926265635, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983065874, 0, 0, 0,
  1988731666, 2271559986, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 1988731411, 2271559971, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309100903, 2586973543, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973544
]⟩

private def group20_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039333470799, group20_pathWords12, 2, [1, 2, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group20_pathWords12.checked 18039333470799 = true from checked_of_cells (cells := group20_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, none, some w10415, some w1044, some w228, some w50, none, none, none, some w25,
  some w1589, none, some w11694, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  some w401, none, none, some w461, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1570, none, none, none, some w2444, some w11401, some w124, none,
  none, none, none, none, none, none, some w2443, some w12975, some w123, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w1576, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, none, none,
  some w2427, some w894, some w398, none, none, none, none, none, none, none, some w6052, some w1295,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527, some w4548, none, none, none, none, none, none, none,
  none, none, some w24759
]
private def group20_pathWords13 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 517094873650, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 0, 517094873635,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729054738, 0, 0, 0, 31763569202,
  36058536498, 40926265650, 0, 0, 0, 0, 0, 0, 0,
  31763569187, 36058536483, 40926265635, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 0, 0,
  1988731666, 2271559986, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 1988731411, 2271559971, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511, 2585871719, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585871720
]⟩

private def group20_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039333471759, group20_pathWords13, 2, [1, 2, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group20_pathWords13.checked 18039333471759 = true from checked_of_cells (cells := group20_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w2131, none, none, none, none, none, none, none, none,
  some w26, some w2130, none, some w30769, some w10415, some w1044, none, some w50, none, none, none, none,
  none, none, none, none, none, some w56, none, none, none, none, some w6979, some w782,
  some w6988, none, none, some w461, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, some w906, some w8072, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w7008, none, none, none, none, none,
  none, none, none, none, none, some w7013, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, some w130, some w342, some w3973, some w302, some w3977, none,
  none, none, none, none, some w1570, some w349, some w4143, some w303, some w5002, some w11401, some w124, some w88,
  none, none, none, some w26189, none, some w26952, some w27326, some w7910, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1672, none, none, some w1746, none, none, none, none,
  none, some w1816, some w86, none, none, some w1203, none, none, none, none, none, none,
  some w232, some w90, some w3166, some w6958, none, none, none, none, none, none, none, some w1552,
  some w113, some w29225, none, none, none, none, none, none, none, none, some w1576, some w10322,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23542, none, none,
  some w2427, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1685
]
private def group20_pathWords14 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298341475105, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298341475090, 0, 448643832370, 517094873650, 581519383090,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 375417090580, 435815068180,
  504266109460, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 662265157510, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157480, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637869705,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 15729124673, 18631729953, 23463568161, 27238441761, 31516631841, 0,
  0, 0, 0, 0, 15729054738, 18631729938, 23463568146, 27238441746, 31516631826,
  36058536498, 40926265650, 45507564562, 0, 0, 0, 18646339875, 0, 28040239523,
  32318429603, 36344961443, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 0, 0, 43781748308, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391572342, 43790206806, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 43790206551, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866856,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1165396242, 0, 0,
  1988731666, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371284
]⟩

private def group20_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901895041551, group20_pathWords14, 3, [1, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group20_pathWords14.checked 17901895041551 = true from checked_of_cells (cells := group20_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, some w10415, some w1044, some w228, some w50, none, none, none, some w25,
  none, none, some w11694, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  none, none, some w598, some w461, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w342, some w14, none, none, none,
  none, none, none, none, some w1570, some w349, some w15, some w1618, some w2444, some w11401, some w124, some w88,
  none, none, none, some w1431, some w111, some w2287, some w2443, some w12975, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1672, none, some w2449, some w1009, none, none, none, none,
  none, some w1816, some w86, none, some w1057, some w1203, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2800, none, none, none, none,
  some w611, some w7300, none, none, none, none, none, none, none, none, some w17688, some w12644,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17741
]
private def group20_pathWords15 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 517094873650, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 0, 517094873635,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662265427540, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18631729953, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15729054738, 18631729938, 23211909906, 27180702258, 31763569202,
  36058536498, 40926265650, 45507564562, 0, 0, 0, 18631729683, 23211909651, 27180702243,
  31763569187, 36058536483, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 0, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 41391589221, 43790206821, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413203, 0,
  0, 0, 0, 2557891603, 2844152851, 0, 0, 0, 0,
  0, 0, 0, 0, 2585888340, 2719512148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719241865
]⟩

private def group20_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039335567887, group20_pathWords15, 3, [2, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group20_pathWords15.checked 18039335567887 = true from checked_of_cells (cells := group20_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, some w100, none, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w490,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w150, some w116, some w14, some w448, some w281, some w526,
  some w80, some w141, none, none, some w17, some w121, some w15, some w373, none, some w1573, some w85, some w142,
  none, none, none, some w158, some w111, some w2597, none, some w2170, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1322, some w8533, some w162, some w365, none, none, none, none,
  none, some w752, some w21, none, none, some w1110, none, none, none, none, none, none,
  some w862, some w23, none, some w11559, none, none, none, none, none, none, none, some w1053,
  some w35, some w187, none, none, none, none, none, none, none, none, some w1129, some w37,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w772, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6861, some w6864, none, none, none, none, none, none, none, none,
  none, some w7283
]
private def group20_pathWords16 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 444690813985, 0, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 15442793505, 18630611745, 23211909921, 27793175585, 32373953569, 36344969761,
  40926266145, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  36344969634, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793171539,
  0, 36344965779, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32373871444, 36344928804, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373871446, 36946650198, 0, 43559131254, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2557891361, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586007160,
  2719176312, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721408905
]⟩

private def group20_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071668535, group20_pathWords16, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group20_pathWords16.checked 18040071668535 = true from checked_of_cells (cells := group20_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w150, some w116, some w14, some w1464, some w281, some w7909,
  some w2504, some w141, none, none, some w17, some w121, some w15, some w373, none, none, none, some w142,
  none, none, none, some w158, some w111, some w2597, none, some w2170, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, some w8533, some w162, some w365, none, none, none, none,
  none, some w146, some w21, none, none, some w1110, none, none, none, none, none, none,
  some w159, some w23, none, some w11559, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12453, some w2525,
  none, none, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14479, none, none, none, none,
  none, some w4558, none, none, none, none, none, none, none, none, none, some w1198
]
private def group20_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36344928801,
  40926263841, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  0, 0, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793171539,
  0, 36344965779, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36344928804, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43559131254, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 965174561, 1164413233, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1112963219, 0,
  0, 0, 0, 0, 2844222755, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222756
]⟩

private def group20_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071668631, group20_pathWords17, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group20_pathWords17.checked 18040071668631 = true from checked_of_cells (cells := group20_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, none, some w431, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w419, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w5819, some w1286,
  some w80, some w41, none, none, some w17, some w121, some w15, none, some w1387, some w1573, some w85, some w204,
  none, none, none, some w158, some w111, none, some w2290, some w2170, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, none, some w1196, none, none, none, none,
  none, some w191, some w21, some w7903, some w1182, some w2989, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w193, some w6877, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966, some w2739, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group20_pathWords18 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 0, 517983196705, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 32366679585, 36946859553,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373949794,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32373892419, 36344965779, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 0, 45507551540, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36342240069, 40926057285, 43914846789, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2557891617, 2838779425, 0, 0, 0, 0, 0, 0,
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

private def group20_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071670327, group20_pathWords18, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group20_pathWords18.checked 18040071670327 = true from checked_of_cells (cells := group20_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, none, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w490,
  some w72, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w150, some w116, some w14, some w1464, some w281, some w7909,
  some w2504, some w141, none, none, some w17, some w121, some w15, some w373, none, none, none, some w142,
  none, none, none, some w158, some w111, some w2597, none, some w2170, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1620, some w8533, some w162, some w365, none, none, none, none,
  none, some w752, some w21, none, none, some w919, none, none, none, none, none, none,
  some w1283, some w23, none, some w11559, none, none, none, none, none, none, none, some w1468,
  some w35, some w187, none, none, none, none, none, none, none, none, some w1711, some w5591,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2655, some w5204,
  none, none, none, none, none, some w6421, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12461, none, none, none, none,
  none, some w2115, none, none, none, none, none, none, none, none, none, some w5226
]
private def group20_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  517982987860, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36344928801,
  40926263841, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  0, 0, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793171539,
  0, 36344965779, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32373954084, 36344928804, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 0, 0, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 0, 43559131254, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 45421438584,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070241, 1114081585, 0, 0, 0,
  0, 0, 2744677921, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1114081699, 0,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2744677924
]⟩

private def group20_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071670551, group20_pathWords19, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 45
  validPaths := (show group20_pathWords19.checked 18040071670551 = true from checked_of_cells (cells := group20_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, none, some w431, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w72, none, none, some w4041, none, none, none, none, none, some w66, none, none,
  none, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w116, some w14, none, some w2751, some w1286,
  some w80, some w141, none, none, some w183, some w121, some w15, none, some w1387, some w1573, some w85, some w142,
  none, none, none, some w158, some w111, none, some w2290, none, none, none, none, none,
  none, none, some w264, some w168, some w7893, some w18609, some w5566, some w1196, none, none, none, none,
  none, some w752, some w169, some w7903, some w1182, some w919, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, some w7412, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7764,
  some w1106, none, none, none, none, some w6877, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, none, none, some w2875,
  none, none, none, none, none, none, none, none, none, some w3520
]
private def group20_pathWords20 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 0, 517983196705, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517982987860, 0, 0, 728120824660, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630611745, 23211909921, 0, 32373954081, 36946859553,
  40926266145, 45507564321, 0, 0, 14049315234, 18630611730, 23211909906, 0, 32373949794,
  36344969634, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  32373892419, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373892404, 36342240084, 40926057300, 45507551540, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36342240069, 40926057285, 45507551541, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 43592726919, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1134065185, 1450742561, 0, 0,
  0, 0, 2838779425, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 0, 0, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222005
]⟩

private def group20_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071670567, group20_pathWords20, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group20_pathWords20.checked 18040071670567 = true from checked_of_cells (cells := group20_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, none, some w59, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w265, none, none, some w419, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w1313, some w188,
  some w80, some w3073, none, none, some w17, some w121, some w15, none, some w254, some w1573, some w85, some w204,
  none, none, none, some w158, some w111, none, some w2674, some w2170, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1374, some w1143, none, some w165, none, none, none, none,
  none, some w191, some w21, some w9287, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w7276, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4319, some w427, none, none, none, none, none, none, none, none,
  none, some w4549
]
private def group20_pathWords21 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 0, 517983327265, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 32366810145, 36946990113,
  40926266145, 45507556385, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32373884259, 36344965779, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32373880404, 36945606228, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36343226949, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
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
  0, 0, 0, 0, 0, 0, 0, 0, 2585867896,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719180681
]⟩

private def group20_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071672375, group20_pathWords21, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group20_pathWords21.checked 18040071672375 = true from checked_of_cells (cells := group20_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, none, some w59, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w265, none, none, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w254, none, none, some w456,
  none, none, none, some w158, some w111, none, some w2674, some w2170, some w16, some w176, none, none,
  none, none, some w156, some w22, some w1541, some w27746, some w2214, some w165, none, none, none, none,
  none, some w146, some w21, some w9287, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12467,
  some w1106, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, some w4326
]
private def group20_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 0, 517983327265, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517981943380, 0, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 0, 43914847554, 0, 0, 0, 18630613539, 23211909651, 0,
  32373884259, 36344965779, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373957924, 36343226964, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36343226949, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164155425, 1450742561, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222245
]⟩

private def group20_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071672471, group20_pathWords22, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group20_pathWords22.checked 18040071672471 = true from checked_of_cells (cells := group20_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, some w100, some w59, some w1592, some w614, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w490,
  some w265, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w150, some w116, some w14, some w1464, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w121, some w15, some w373, some w254, none, none, some w142,
  none, none, none, some w158, some w111, some w2597, some w2674, some w2170, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1322, some w8533, some w162, some w165, none, none, none, none,
  none, some w752, some w21, some w9287, some w160, some w475, none, none, none, none, none, none,
  some w11381, some w23, none, some w11559, none, none, none, none, none, none, none, some w13031,
  some w35, some w187, none, none, none, none, none, none, none, none, some w13123, some w37,
  none, none, none, none, none, none, none, none, none, some w13165, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12467,
  none, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1051
]
private def group20_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 444690813985, 517983327265, 581519452465, 654820256305,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  517981943380, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 32373957954,
  0, 0, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793171539,
  32373884259, 36344965779, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32373871444, 36344928804, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 36343226949, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373884214, 36946650198, 0, 43559131254, 0, 0,
  0, 0, 0, 0, 0, 36945810279, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41377150584, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43559118729, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164155425, 0, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222244
]⟩

private def group20_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071672599, group20_pathWords23, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group20_pathWords23.checked 18040071672599 = true from checked_of_cells (cells := group20_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, none, none, some w807, some w110, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, none, none, some w419, none, none, none, none, none, some w66, some w6555, none,
  none, some w5089, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, none, some w116, some w1319, none, none, none,
  none, some w1275, none, none, none, some w121, some w1412, none, none, none, none, some w1349,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w264, none, none, none, none, some w1036, none, none, none, none,
  none, none, none, none, none, some w5856, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5479, none, some w3508,
  some w1106, none, none, none, none, some w244, none, none, none, some w7770, some w1840, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, none, none, some w1943,
  none, none, none, none, none, none, none, none, none, some w4131
]
private def group20_pathWords24 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 0, 0, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 517981943365, 0, 0, 696113460805, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 0, 18630611745, 22657143585, 0, 0, 0,
  0, 45507560225, 0, 0, 0, 18630611730, 22657143570, 0, 0,
  0, 0, 45507560210, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  0, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 43546867269, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634801, 0, 1182307105, 1450742561, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 1182307090, 1450742546, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 0, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222277
]⟩

private def group20_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071680551, group20_pathWords24, 2, [0, 1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group20_pathWords24.checked 18040071680551 = true from checked_of_cells (cells := group20_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, some w797, none, some w721, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w419, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w1901, some w6136,
  some w80, some w41, none, none, some w17, some w121, some w15, some w1550, none, some w1199, some w85, some w204,
  none, none, none, some w158, some w111, some w277, none, some w2150, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w284, none, some w1100, none, none, none, none, none, none,
  some w222, some w23, some w1175, some w1949, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w193, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w14747
]
private def group20_pathWords25 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 434926880545, 0, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 31763700257, 36830537505,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27182930034, 0,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27181681059,
  0, 36946011459, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40921805910, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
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
  0, 2725663801
]⟩

private def group20_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071733815, group20_pathWords25, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group20_pathWords25.checked 18040071733815 = true from checked_of_cells (cells := group20_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, none, some w419, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w3979, some w11411,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, some w158, some w111, some w277, none, some w2170, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, some w1285, some w343, some w2218, none, none, none, none,
  none, some w146, some w21, some w284, none, some w1110, none, none, none, none, none, none,
  some w159, some w23, none, some w1949, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12466,
  none, none, none, some w751, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2661, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group20_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 31763638577, 36344867121,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630613539, 23211909651, 27181681059,
  0, 36344965779, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36827199060, 41390601812, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1160218929, 0, 0, 0,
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

private def group20_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071733911, group20_pathWords26, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group20_pathWords26.checked 18040071733911 = true from checked_of_cells (cells := group20_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w490,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w150, some w116, some w14, some w1464, some w281, some w1575,
  some w2504, some w141, none, none, some w17, some w121, some w15, some w373, none, none, none, some w142,
  none, none, none, some w158, some w111, some w2597, none, some w2170, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1322, some w1585, some w162, some w365, none, none, none, none,
  none, some w752, some w21, some w284, none, some w1110, none, none, none, none, none, none,
  some w862, some w23, none, some w1195, none, none, none, none, none, none, none, some w1053,
  some w35, some w187, none, none, none, none, none, none, none, none, some w1129, some w37,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w8379,
  none, none, none, some w2067, none, some w11212, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w10083,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8450
]
private def group20_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36946929441,
  40926263841, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  0, 0, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793171539,
  0, 36344965779, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32373871444, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 36946650981, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373871446, 36946650198, 0, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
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

private def group20_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071734039, group20_pathWords27, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group20_pathWords27.checked 18040071734039 = true from checked_of_cells (cells := group20_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w797, none, some w721, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  none, some w97, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w116, some w14, some w6902, some w1901, some w1575,
  some w80, some w141, none, none, some w183, some w121, some w15, some w1550, none, some w1199, some w85, some w142,
  none, none, none, some w158, some w111, none, none, some w2150, none, none, none, none,
  none, none, some w264, some w168, some w1322, some w9311, some w343, some w8638, none, none, none, none,
  none, some w752, some w169, some w284, none, some w1100, none, none, none, none, none, none,
  some w862, some w174, some w1175, some w1195, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w8379,
  none, some w149, none, none, none, some w11212, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841, none, none, none, some w3817,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3055
]
private def group20_pathWords28 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434926880545, 0, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 591146415700, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630611745, 23211909921, 27182860065, 31763700257, 36946929441,
  40926266145, 45507564321, 0, 0, 14049315234, 18630611730, 23211909906, 27182930034, 0,
  36946859634, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36946011459, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36946011444, 41390601812, 45507285844, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36946650981, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 40921805910, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161398049, 0, 1737073441, 0,
  0, 0, 2838849313, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204, 0, 0, 0, 2844205364, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205910
]⟩

private def group20_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071734055, group20_pathWords28, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group20_pathWords28.checked 18040071734055 = true from checked_of_cells (cells := group20_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, none, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, none, some w419, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w3979, some w1375,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, some w158, some w111, some w277, none, some w2170, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w343, some w13195, none, none, none, none,
  none, some w191, some w21, some w284, none, some w2989, none, none, none, none, none, none,
  some w222, some w23, none, some w1949, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5204,
  none, none, none, some w751, none, some w6421, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12577, none, some w5226,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2739
]
private def group20_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 0, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 31763638577, 36344965681,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630613539, 23211909651, 27181681059,
  0, 36344965779, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 41390601812, 43914831444, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 0, 43914846789, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114081585, 0, 0, 0,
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

private def group20_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071735831, group20_pathWords29, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 45
  validPaths := (show group20_pathWords29.checked 18040071735831 = true from checked_of_cells (cells := group20_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, some w797, some w431, some w721, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w72, some w97, none, some w419, none, none, none, none, none, some w66, none, none,
  none, some w154, none, none, none, none, none, none, some w74, none, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, some w6902, some w5819, some w1286,
  some w80, some w7987, none, none, some w183, some w121, some w15, some w1550, some w1387, some w1199, some w85, some w204,
  none, none, none, some w158, some w111, none, some w2290, some w2150, none, some w15494, none, none,
  none, none, some w264, some w168, some w1481, some w266, some w343, some w1196, none, none, none, none,
  none, some w308, some w169, some w7903, some w1182, some w1100, none, none, none, none, none, none,
  some w336, some w174, some w1175, some w1875, none, none, none, none, none, none, none, some w5838,
  some w167, some w7412, none, none, none, none, none, none, none, none, some w7958, some w15450,
  none, none, none, none, none, none, none, none, none, some w7978, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1106, some w149, none, none, none, some w6877, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w23796, none, none, none, some w7301, none, none,
  none, none, none, none, none, none, none, some w14738
]
private def group20_pathWords30 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 434926880545, 517983196705, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 591146415700, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 27182860065, 32366679585, 36946859553,
  40926266145, 45420472097, 0, 0, 14049315234, 18630611730, 23211909906, 27182930034, 32373949794,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32373892419, 36946011459, 0, 45507306819, 0, 0, 0, 0, 23211909684,
  27793170740, 32366470740, 36946650708, 41390601812, 45507551540, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36342240069, 40926057285, 45507285829, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36946859559, 41373877607, 43592726919, 0,
  0, 0, 0, 0, 0, 0, 0, 41393939064, 45420470904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827734409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742561, 1737073441, 0,
  0, 0, 2838779425, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1652069189, 0, 0, 0, 2844205893, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2719193206
]⟩

private def group20_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071735847, group20_pathWords30, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group20_pathWords30.checked 18040071735847 = true from checked_of_cells (cells := group20_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, some w182, some w59, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w265, some w97, none, some w790, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w254, none, none, some w456,
  none, none, none, some w158, some w111, some w277, some w2674, some w2170, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1374, some w1143, some w1403, some w165, none, none, none, none,
  none, some w191, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, some w1949, none, none, none, none, none, none, none, some w1355,
  some w35, some w187, none, none, none, none, none, none, none, none, some w1449, some w5870,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7269, some w2017, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24563, some w4551, none, none, none, none, none, none, none, none,
  none, some w4549
]
private def group20_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 434906896945, 517983327265, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 0, 43914847554, 0, 0, 0, 18630613539, 23211909651, 27181681059,
  32373884259, 36344965779, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32373880404, 36945606228, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 45422559864,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2302039073, 2587251745, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2472886904,
  2741322360, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719180681
]⟩

private def group20_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071737879, group20_pathWords31, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group20_pathWords31.checked 18040071737879 = true from checked_of_cells (cells := group20_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, some w797, none, some w721, some w110, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w97, none, some w419, none, none, none, none, none, some w66, some w1405, some w1176,
  none, some w5089, none, none, none, none, none, none, some w74, none, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w116, some w1319, some w6902, some w1901, some w13039,
  some w80, some w1275, none, none, some w183, some w121, some w1412, some w1550, none, some w1199, some w85, some w1349,
  none, none, none, some w1463, some w111, none, none, some w2150, none, none, none, none,
  none, none, some w264, some w168, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w308, some w169, some w7370, some w2545, some w1100, none, none, none, none, none, none,
  some w1847, some w174, some w1175, some w7995, none, none, none, none, none, none, none, some w1979,
  some w167, none, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1106, none, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2111
]
private def group20_pathWords32 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 434926880545, 0, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591146415700, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 591146415685, 0, 696113460805, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18630611745, 22657143585, 27182860065, 31763700257, 36946863905,
  40926266145, 45507560225, 0, 0, 14049315234, 18630611730, 22657143570, 27182930034, 0,
  36946859634, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 36946011459, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36827199045, 41390601797, 45507285829, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 40921805910, 45507285830, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742561, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309100357
]⟩

private def group20_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071741991, group20_pathWords32, 3, [0, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group20_pathWords32.checked 18040071741991 = true from checked_of_cells (cells := group20_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, some w994, some w431, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w72, some w426, none, some w705, none, none, none, none, none, some w66, none, none,
  none, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, none, some w5819, some w1286,
  some w80, some w449, none, none, some w183, some w121, some w15, some w1725, some w1387, some w1573, some w85, some w204,
  none, none, none, some w158, some w111, none, some w2290, none, none, none, none, none,
  none, none, some w264, some w168, some w1481, some w266, some w1239, some w1196, none, none, none, none,
  none, some w308, some w169, some w7375, some w1182, some w2128, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w5835,
  some w167, some w7412, none, none, none, none, none, none, none, none, some w6496, some w161,
  none, none, none, none, none, none, none, none, none, some w6166, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7764,
  none, none, some w3130, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1788, some w17569, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group20_pathWords33 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 434923674145, 517983196705, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 591129704020, 0, 728117618260, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 0, 32366679585, 36946859553,
  40926266145, 45507564593, 0, 0, 14049315234, 18630611730, 23211909906, 27182729634, 32373949794,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32373892419, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32366470740, 36946650708, 40922850900, 45507551540, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945949509, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945941559, 41373877607, 43592726919, 0,
  0, 0, 0, 0, 0, 0, 0, 41379251064, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43592726409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1134065185, 0, 0, 1985231393,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023366964, 2309121844, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group20_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071801383, group20_pathWords33, 3, [0, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group20_pathWords33.checked 18040071801383 = true from checked_of_cells (cells := group20_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, some w994, none, some w807, some w110, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w426, none, some w419, none, none, none, none, none, some w66, some w1405, some w5343,
  none, some w5089, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w116, some w1319, some w11312, some w1901, some w526,
  some w80, some w1275, none, none, some w183, some w121, some w1412, some w1725, none, some w1573, some w85, some w1349,
  none, none, none, some w1463, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, none, some w1522, some w1226, some w1036, none, none, none, none,
  none, some w308, some w169, some w13030, some w10285, some w5856, none, none, none, none, none, none,
  some w1847, some w174, none, none, none, none, none, none, none, none, none, some w1979,
  some w167, none, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3508,
  some w1106, none, none, none, none, some w9192, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, none, none, some w9155,
  none, none, none, none, none, none, none, none, none, some w24946
]
private def group20_pathWords34 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 434923674145, 0, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 591129704005, 0, 696113460805, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18630611745, 22657143585, 26901781025, 31763700257, 36344969761,
  40926266145, 45507560225, 0, 0, 14049315234, 18630611730, 22657143570, 27182729634, 0,
  36344969634, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36945753684, 41373890132, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945753669, 41373890117, 43546867269, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182307105, 1450742561, 0, 0,
  0, 0, 2844222513, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 0, 0, 2719184468, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2719184453
]⟩

private def group20_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071807527, group20_pathWords34, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group20_pathWords34.checked 18040071807527 = true from checked_of_cells (cells := group20_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w4835, none, some w11660, none, some w807, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, some w490,
  none, some w7000, none, some w419, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w6999, none, some w4039,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w9198, some w7842, some w116, some w18202, some w1216, some w1901, some w18589,
  some w80, some w1335, none, none, some w183, some w121, none, some w1232, none, some w1573, some w85, some w1348,
  none, none, none, some w158, some w1120, some w1789, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1322, some w10233, some w10284, some w1036, none, none, none, none,
  none, some w752, some w169, some w3282, some w2299, some w6163, none, none, none, none, none, none,
  some w862, some w174, some w13120, some w6165, none, none, none, none, none, none, none, some w7923,
  some w167, none, none, none, none, none, none, none, none, none, some w9347, some w161,
  none, none, none, none, none, none, none, none, none, some w10308, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14509, some w1841, none, some w6856, none, none,
  none, none, none, none, none, some w5486, none, some w2111, none, none, none, none,
  none, none, none, none, none, some w6406
]
private def group20_pathWords35 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 289213553185, 0, 434672015905, 0, 581519514145, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 591129695860, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129695350, 0, 696113460310, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434149169, 14302091809, 18630611745, 23207320097, 27186991905, 31763700257, 36311374369,
  40926266145, 45507433249, 0, 0, 14049315234, 18630611730, 0, 27186991890, 0,
  36344969634, 40926266130, 45507433234, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36945745524, 41373881972, 43546867284, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36945741669, 41373878117, 43507091269, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 41373881462, 43546866774, 0, 0,
  0, 0, 0, 0, 0, 36945605959, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881464, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506812809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1395300468, 1737073204, 0, 2309100372, 0, 0, 0, 0, 0,
  0, 0, 1737073205, 0, 2309100357, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309100374
]⟩

private def group20_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17765194023719, group20_pathWords35, 3, [3, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group20_pathWords35.checked 17765194023719 = true from checked_of_cells (cells := group20_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w658, some w740, some w3, none, some w84, none, some w19633, some w19756, some w19889, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, some w25,
  none, some w322, none, none, none, some w741, none, none, none, none, some w4189, none,
  some w72, none, none, some w419, none, none, none, none, none, some w3705, none, some w252,
  none, none, none, none, none, none, none, none, none, none, none, some w4039,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, some w2621, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w6882, some w9202, some w116, some w202, some w1216, some w18410, some w18590,
  some w6147, some w4831, none, none, some w3142, some w121, some w203, some w1232, none, none, none, some w29403,
  none, none, none, some w158, some w1120, some w1789, none, some w18591, some w2895, some w5300, none, none,
  none, none, some w12816, some w5247, some w1481, some w266, none, some w1036, none, none, none, none,
  none, some w11309, some w3984, some w9303, some w3679, some w15447, none, none, none, none, none, none,
  none, none, none, some w6165, none, none, none, none, none, none, none, some w6480,
  some w2024, some w7426, none, none, none, none, none, none, none, none, some w7386, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14629, some w17667, some w6421, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24554, some w11189, none, none, none, none, none, none, none, none,
  none, some w25024
]
private def group20_pathWords36 : PathTable 10 := ⟨#[
  0, 164625947185, 251665864225, 298089816865, 0, 434991899425, 0, 580984678705, 654786832945,
  702637430305, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 728118944275, 0, 0, 0, 0, 369924675700, 0,
  517982987860, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  421236672325, 0, 591146411845, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 696113460310, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 726674068600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289121585, 15442662945, 18630611745, 22675039009, 27186991905, 31228864817, 36311542321,
  40924176945, 45507434017, 0, 0, 15729116514, 18630611730, 22675038994, 27186991890, 0,
  0, 0, 43914839394, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 36311542419, 40924176915, 45507434019, 0, 0, 0, 0, 23120287860,
  26327292020, 32366470740, 36946650708, 0, 43546867284, 0, 0, 0, 0,
  0, 26327222085, 32373936741, 36827195205, 41390597957, 45417129797, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 43546866774, 0, 0,
  0, 0, 0, 0, 0, 36827194695, 41390597447, 45417129287, 0,
  0, 0, 0, 0, 0, 0, 0, 39479301240, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2269471281, 2557761057, 2744677921, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468762744,
  2737198200, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2724546441
]⟩

private def group20_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071932423, group20_pathWords36, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group20_pathWords36.checked 18040071932423 = true from checked_of_cells (cells := group20_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w1362, some w84, none, some w807, some w110, some w13, none, none,
  none, some w2, some w1361, some w83, none, none, none, some w12, none, none, none, some w25,
  some w6536, some w322, none, none, none, none, none, none, none, none, some w77, none,
  none, none, none, some w419, none, none, none, none, none, some w66, some w1405, some w967,
  none, some w5089, none, none, none, none, none, none, some w74, none, none, some w4039,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, none, none, some w7856, some w1216, none, none,
  none, some w1275, none, none, none, none, some w7855, some w1232, none, none, none, some w1349,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w308, none, none, none, some w5856, none, none, none, none, none, none,
  none, none, none, some w29016, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6834, none, none,
  some w3951, some w12511, none, none, none, some w1944, none, none, none, none, some w6840, some w14538,
  none, none, none, some w4557, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, none, none, some w3264, none, none,
  none, none, none, none, none, none, none, some w25003
]
private def group20_pathWords37 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 370567389985, 434991899425, 0, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 370567389715, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 591129692005, 0, 696113460805, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696113460310, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 0, 0, 23160460065, 27186991905, 0, 0,
  0, 45507560225, 0, 0, 0, 0, 23160460050, 27186991890, 0,
  0, 0, 45507560210, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 0, 0, 0, 43546867269, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 43507091270, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634289, 0, 0, 1417188129, 1685623585, 0,
  0, 0, 2844214049, 0, 0, 0, 0, 1417188114, 1685623570,
  0, 0, 0, 2844214034, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 0, 2744677957, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2721679174
]⟩

private def group20_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071938599, group20_pathWords37, 2, [0, 1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group20_pathWords37.checked 18040071938599 = true from checked_of_cells (cells := group20_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w84, none, some w721, some w110, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, none,
  none, some w97, none, some w419, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w905, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w202, some w1216, some w1901, some w6136,
  some w80, some w7987, none, none, some w183, some w121, some w203, some w1232, none, some w1199, some w85, some w204,
  none, none, none, some w158, some w1120, some w1789, none, some w2150, none, none, none, none,
  none, none, some w264, some w168, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w308, some w169, some w1692, some w2299, some w1100, none, none, none, none, none, none,
  some w336, some w174, some w1175, some w1875, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5776
]
private def group20_pathWords38 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434991899425, 0, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591146415700, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591146415190, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 22675039009, 27186991905, 31763700257, 36830537505,
  40926266145, 45420472097, 0, 0, 14049315234, 18630611730, 22675038994, 27186991890, 0,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 36946011459, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946650949, 41373878117, 45507285829, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267100246
]⟩

private def group20_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071995943, group20_pathWords38, 3, [0, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group20_pathWords38.checked 18040071995943 = true from checked_of_cells (cells := group20_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w9420, some w30606, none, some w807, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w77, some w1162,
  none, none, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w89, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w150, some w116, some w12824, some w26764, some w1901, some w15166,
  some w80, some w973, none, none, some w183, some w121, none, none, none, some w1573, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, some w2170, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, none, none, some w1036, none, none, none, none,
  none, some w191, some w169, none, none, some w1110, none, none, none, none, none, none,
  some w222, some w174, some w2762, some w5854, none, none, none, none, none, none, none, some w1521,
  some w167, some w187, none, none, none, none, none, none, none, none, some w1622, some w1771,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14462, some w4116,
  none, none, none, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7252, none, none, none, none,
  none, some w8465, none, none, none, none, none, none, none, none, none, some w25004
]
private def group20_pathWords39 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390555185, 435815064625, 0, 581519514145, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 15442793505, 18630611745, 23211881505, 27238413345, 31763700257, 36327103009,
  40926266145, 45507494689, 0, 0, 14049315234, 18630611730, 0, 0, 0,
  36344969634, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 36344965779, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27792708165, 32373871429, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32366470230, 36945605718, 41373877622, 43507091286, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 965170209, 1165529889, 0, 0, 0,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1165531683, 0,
  0, 0, 0, 0, 2844218403, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2721679188
]⟩

private def group20_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17765194285623, group20_pathWords39, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group20_pathWords39.checked 17765194285623 = true from checked_of_cells (cells := group20_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w419, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w302, some w3979, some w11405,
  some w79, some w41, none, none, some w17, some w121, some w15, some w303, none, none, none, some w456,
  none, none, none, some w1052, some w111, some w1121, none, some w2170, some w16, some w333, none, none,
  none, none, some w156, some w1970, some w352, none, none, some w2218, none, none, none, none,
  none, some w146, some w21, none, none, some w1110, none, none, none, none, none, none,
  some w159, some w23, some w1250, some w5854, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14462, some w4116,
  none, none, none, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7252, none, none, none, none,
  none, some w14855, none, none, none, none, none, none, none, none, none, some w1198
]
private def group20_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27238441761, 31763638577, 36327041329,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27238441746, 0,
  0, 0, 43914847554, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 36344965779, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 32373936724, 0, 0, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390589302, 43507091286, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 965170209, 1165529889, 0, 0, 0,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1165531683, 0,
  0, 0, 0, 0, 2844217875, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222756
]⟩

private def group20_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040072192663, group20_pathWords40, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group20_pathWords40.checked 18040072192663 = true from checked_of_cells (cells := group20_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w150, some w116, some w14, some w302, some w281, some w7909,
  some w2504, some w141, none, none, some w17, some w121, some w15, some w303, none, none, none, some w142,
  none, none, none, some w1052, some w111, some w1121, none, some w2170, some w16, some w333, none, none,
  none, none, some w156, some w1970, some w1322, some w8533, some w162, some w1626, none, none, none, none,
  none, some w752, some w21, none, none, some w1110, none, none, none, none, none, none,
  some w862, some w23, some w1250, some w5854, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14462, some w4116,
  none, none, none, none, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7252, none, none, none, none,
  none, some w8465, none, none, none, none, none, none, none, none, none, some w3819
]
private def group20_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 15442793505, 18630611745, 23211909921, 27238441761, 32373953569, 36344928801,
  40926263841, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27238441746, 0,
  0, 0, 45507564306, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 36344965779, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 32373871444, 36344928804, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373871446, 36946650198, 41390589302, 43507091286, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 965170209, 1165529889, 0, 0, 0,
  0, 0, 2844218145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1165531683, 0,
  0, 0, 0, 0, 2844218403, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844218148
]⟩

private def group20_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040072192791, group20_pathWords41, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group20_pathWords41.checked 18040072192791 = true from checked_of_cells (cells := group20_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, none, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, none, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w116, some w14, some w302, some w1901, some w526,
  some w80, some w973, none, none, some w183, some w121, some w15, some w303, none, some w1573, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, none, none, none, none, none,
  none, none, some w1599, some w168, some w1322, none, none, some w1036, none, none, none, none,
  none, some w752, some w169, none, none, some w1110, none, none, none, none, none, none,
  some w862, some w174, some w2762, some w5854, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, some w14456, none, some w4116,
  none, none, none, none, none, some w2114, none, none, none, some w7768, none, none,
  none, none, none, some w7838, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3139
]
private def group20_pathWords42 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 0, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18630611745, 23211909921, 27238441761, 31763700257, 36344969761,
  40926266145, 45507494689, 0, 0, 14049315234, 18630611730, 23211909906, 27238441746, 0,
  36344969634, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 0, 0, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 32373871444, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 41373877622, 43507091286, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634545, 0, 1165529889, 0, 0, 0,
  0, 0, 2844218145, 0, 0, 0, 1165529874, 0, 0,
  0, 0, 0, 2844218130, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222772
]⟩

private def group20_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040072192807, group20_pathWords42, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group20_pathWords42.checked 18040072192807 = true from checked_of_cells (cells := group20_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w10377, some w704, some w8670, none, some w807, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  some w265, some w7469, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w116, some w1282, some w15024, some w1901, some w15166,
  some w80, some w973, none, none, some w183, some w121, some w4329, some w11310, none, some w1573, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, none, none, none, none, none,
  none, none, some w1599, some w168, some w1374, some w1143, some w11499, some w1036, none, none, none, none,
  none, some w308, some w169, some w8549, none, some w1110, none, none, none, none, none, none,
  some w336, some w174, some w2762, some w5854, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4116,
  none, some w2425, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841, none, some w8421, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3957
]
private def group20_pathWords43 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 289465211425, 361691126305, 426367293985, 0, 581519514145, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  517981943380, 591129700180, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18630611745, 23211909681, 27737168417, 31763700257, 36327103009,
  40926266145, 45507494689, 0, 0, 14049315234, 18630611730, 22605695394, 26647955874, 0,
  36344969634, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 0, 0, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 32373880404, 36945606228, 41373886292, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606261, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373877622, 43507091286, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165529889, 0, 1702400801, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204, 0, 2309109332, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309108822
]⟩

private def group20_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17765194289703, group20_pathWords43, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group20_pathWords43.checked 17765194289703 = true from checked_of_cells (cells := group20_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w24, some w8000, some w1798, some w137, some w2033, none, some w807, some w110, some w13, none, none,
  none, some w1797, some w136, some w2032, none, none, none, some w12, none, none, none, some w5316,
  some w744, some w5607, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, none, none, some w419, none, none, none, none, none, some w66, some w1405, some w8704,
  none, some w5089, none, none, none, none, none, none, some w74, some w1245, none, some w32367,
  none, none, none, none, none, none, none, some w8053, none, none, none, none,
  none, none, none, none, none, none, some w8070, none, none, none, none, none,
  none, none, none, none, none, some w8079, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w18125, some w1412, some w18259, none, none, none, some w993,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1599, some w168, none, none, none, some w1036, none, none, none, none,
  none, some w308, none, none, none, some w5856, none, none, none, none, none, none,
  none, none, none, some w29085, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7768, some w1840, some w8392,
  none, none, none, some w9191, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7257, some w1841, none, none, none, some w1943,
  none, none, none, none, none, some w1614, none, none, none, some w3264, none, none,
  none, none, none, none, none, none, none, some w25242
]
private def group20_pathWords44 : PathTable 10 := ⟨#[
  0, 182946518065, 225040701985, 302116348705, 362514326305, 430965367585, 0, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 302116348690, 362514326290, 430965367570, 0, 0,
  0, 728121033490, 0, 0, 0, 302116348435, 362514326035, 430965367315, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 591129691765, 0, 696113460805, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 696113460550, 0, 0, 0,
  0, 0, 0, 0, 591129691735, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982045560, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108078985,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18882269970, 22657143570, 26935333650, 0,
  0, 0, 45507494674, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 0, 0, 0, 43546867269, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 43546867014, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1165529874, 1450742546, 1702400786,
  0, 0, 0, 2844218418, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637748, 1737073204, 0, 0, 0, 2744677972, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 0, 2744677957, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2744677702
]⟩

private def group20_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040072200743, group20_pathWords44, 2, [1, 3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group20_pathWords44.checked 18040072200743 = true from checked_of_cells (cells := group20_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, some w419, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w302, some w3979, some w11405,
  some w79, some w41, none, none, some w17, some w121, some w15, some w303, none, none, none, some w456,
  none, none, none, some w1052, some w111, some w1121, none, some w2170, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w284, none, some w1110, none, none, none, none, none, none,
  some w222, some w23, some w1250, some w1949, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w751, some w193, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7799, some w2018, none, none, none, none, none, none, none, none,
  none, some w4125
]
private def group20_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27238441761, 31763638577, 36327041329,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27238441746, 0,
  0, 0, 43914847554, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 36344965779, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390589302, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560241, 2557891617, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467448184,
  2735883640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067913
]⟩

private def group20_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040072258071, group20_pathWords45, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group20_pathWords45.checked 18040072258071 = true from checked_of_cells (cells := group20_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w797, none, some w721, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, some w97, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w116, some w14, some w302, some w1901, some w5559,
  some w80, some w973, none, none, some w183, some w121, some w15, some w303, none, some w1199, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, some w2150, none, none, none, none,
  none, none, some w1599, some w168, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w308, some w169, some w284, none, some w1100, none, none, none, none, none, none,
  some w336, some w174, some w1175, some w1875, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4116,
  none, some w2425, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841, none, some w6062, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5776
]
private def group20_pathWords46 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434926880545, 0, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 591146415700, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18630611745, 23211909921, 27238441761, 31763700257, 36946859809,
  40926266145, 45507494689, 0, 0, 14049315234, 18630611730, 23211909906, 27238441746, 0,
  36946859634, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 36946011459, 0, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946650981, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165529889, 0, 1702400801, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204, 0, 2301785684, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267100246
]⟩

private def group20_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040072258087, group20_pathWords46, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group20_pathWords46.checked 18040072258087 = true from checked_of_cells (cells := group20_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w994, none, some w807, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, some w426, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w116, some w5523, some w15024, some w1901, some w15166,
  some w80, some w973, none, none, some w183, some w121, none, some w1725, none, some w1573, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, none, none, none, none, none,
  none, none, some w1599, some w168, none, some w1522, some w1226, some w1036, none, none, none, none,
  none, some w308, some w169, some w1218, none, some w1110, none, none, none, none, none, none,
  some w336, some w174, some w2762, some w5854, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4116,
  none, some w2425, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841, none, some w17567, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3957
]
private def group20_pathWords47 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 434923674145, 0, 581519514145, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 591129704020, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18630611745, 22606813729, 27737168417, 31763700257, 36327103009,
  40926266145, 45507494689, 0, 0, 14049315234, 18630611730, 0, 27182729634, 0,
  36344969634, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 0, 0, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 36945753684, 41373890132, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606501, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373877622, 43507091286, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165529889, 0, 1702400801, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204, 0, 2309109588, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309108822
]⟩

private def group20_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17765194416679, group20_pathWords47, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group20_pathWords47.checked 17765194416679 = true from checked_of_cells (cells := group20_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w84, none, some w807, some w110, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, none, none, some w419, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w8705, none, some w4039,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, none, some w116, none, some w1216, none, none,
  none, some w973, none, none, none, some w121, none, some w1232, none, none, none, some w993,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w168, none, none, none, some w1036, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6165, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6834, none, some w4116,
  none, some w2425, none, none, none, some w1944, none, none, none, some w7768, none, some w8392,
  none, none, none, some w4557, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841, none, none, none, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12680
]
private def group20_pathWords48 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434991899425, 0, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691990, 0, 696113460310, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 0, 18630611745, 0, 27186991905, 0, 0,
  0, 45507494689, 0, 0, 0, 18630611730, 0, 27186991890, 0,
  0, 0, 45507494674, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793170740, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 43546866774, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634289, 0, 1165529889, 0, 1702400801, 0,
  0, 0, 2844214049, 0, 0, 0, 1165529874, 0, 1702400786,
  0, 0, 0, 2844214034, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204, 0, 0, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2744677462
]⟩

private def group20_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040072454695, group20_pathWords48, 2, [0, 1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group20_pathWords48.checked 18040072454695 = true from checked_of_cells (cells := group20_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w3075, some w166, some w3, none, none, none, none, none, some w2469, none, none,
  some w26, some w2, none, some w845, some w1111, some w2999, some w228, some w579, none, none, none, some w25,
  none, some w1527, some w1556, some w2837, some w227, some w56, none, none, none, none, some w27, none,
  none, some w311, some w598, some w32404, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w11756,
  none, none, none, none, none, none, none, some w39, none, some w11755, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, none, none,
  none, some w2765, none, none, some w613, some w121, some w15, some w5249, some w11357, some w913, some w124, some w88,
  none, none, none, some w158, some w111, some w2287, some w6118, some w881, some w123, some w93, none, none,
  none, none, some w656, some w82, none, some w4595, some w928, some w4623, none, none, none, none,
  none, some w773, some w86, some w958, some w1057, some w11558, none, none, none, none, none, none,
  some w832, some w90, none, some w11586, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3950, none, none, none, some w1295,
  some w611, none, none, none, none, none, none, none, none, some w17546, some w17609, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7800
]
private def group20_pathWords49 : PathTable 10 := ⟨#[
  0, 181353801025, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  696749876545, 0, 0, 251665994770, 298089816850, 0, 434890119730, 508217039410, 581519358370,
  654820250530, 702637560850, 0, 0, 0, 298089816595, 0, 434890119715, 508217039395,
  581519354515, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 662265427540, 696749487700, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 696749855830, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 696749475175, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 0, 0,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 27180632370, 31763564850,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27180702243,
  31763540627, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36828182100, 41391584852, 45418116692, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36946712421, 41391589221, 43546865989, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 43914826838, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411171, 0,
  0, 0, 2271559971, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 2301720148, 2468443732, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467583608
]⟩

private def group20_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040073798159, group20_pathWords49, 3, [2, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group20_pathWords49.checked 18040073798159 = true from checked_of_cells (cells := group20_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w143, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1973, some w11411,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, some w158, some w111, none, some w248, some w2170, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, none, some w1345, some w2218, none, none, none, none,
  none, some w146, some w21, none, some w282, some w1603, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12453, some w1281,
  none, none, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5764, none, none, none, none,
  none, some w4558, none, none, none, none, none, none, none, none, none, some w1198
]
private def group20_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218087985, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 31763630385, 36344867121,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630613539, 23211909651, 0,
  31763630499, 36344965779, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 0, 39479440980, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 965174561, 1164411441, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411411, 0,
  0, 0, 0, 0, 2844222755, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222756
]⟩

private def group20_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040075862679, group20_pathWords50, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group20_pathWords50.checked 18040075862679 = true from checked_of_cells (cells := group20_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w143, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w490,
  none, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w150, some w116, some w14, some w1464, some w281, some w7909,
  some w1905, some w141, none, none, some w17, some w121, some w15, some w373, none, none, none, some w142,
  none, none, none, some w158, some w111, some w2597, some w248, some w2170, some w16, some w92, none, none,
  none, none, some w156, some w22, some w2077, some w8533, some w162, some w365, none, none, none, none,
  none, some w752, some w21, none, some w282, some w1603, none, none, none, none, none, none,
  some w862, some w23, some w2216, some w10348, none, none, none, none, none, none, none, some w1053,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w1129, some w37,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4115,
  none, none, none, none, some w772, some w3963, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2432, some w5787,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14748
]
private def group20_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218087985, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  0, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36344928801,
  41395058721, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  0, 0, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793171539,
  31763630499, 36344965779, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31763109924, 36344928804, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32373871446, 36946650198, 41394907254, 45421439094, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161467937, 0, 0, 0,
  0, 2557891361, 2740353057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891364, 2740353060, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2726782265
]⟩

private def group20_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040075862807, group20_pathWords51, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 45
  validPaths := (show group20_pathWords51.checked 18040075862807 = true from checked_of_cells (cells := group20_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, some w627, some w807, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  none, none, some w62, some w659, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w116, some w14, some w2668, some w5816, some w526,
  some w80, some w141, none, none, some w183, some w121, some w15, none, some w1619, some w1573, some w85, some w142,
  none, none, none, some w158, some w111, none, none, none, some w3068, none, none, none,
  none, none, some w264, some w168, some w1322, none, some w10288, some w326, none, none, none, none,
  none, some w752, some w169, none, some w282, some w1603, none, none, none, none, none, none,
  some w862, some w174, none, some w1356, none, none, none, none, none, none, none, some w1053,
  some w2213, some w1389, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w5576, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7763,
  none, none, none, none, some w772, some w3963, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4120, some w12646,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14748
]
private def group20_pathWords52 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 508219267105, 581519514145, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630611745, 23211909921, 27182929953, 31763699745, 36344969761,
  40926266145, 45507564321, 0, 0, 14049315234, 18630611730, 23211909906, 0, 31763704194,
  36344969634, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 41381487939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 0, 41381487924, 43774408276, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 40837006695, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43628516409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1129740321, 0, 0, 0,
  0, 2557891361, 2740353057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2468902484, 2726782260, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2726782265
]⟩

private def group20_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040075862823, group20_pathWords52, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group20_pathWords52.checked 18040075862823 = true from checked_of_cells (cells := group20_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w143, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1973, some w1375,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, some w158, some w111, none, some w248, some w2170, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w1345, some w326, none, none, none, none,
  none, some w191, some w21, none, some w282, some w2989, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w193, some w6421, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3381, some w5226,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group20_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508218087985, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 31763630385, 36344965681,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630613539, 23211909651, 0,
  31763630499, 36344965779, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41390606181, 43914846789, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 2557891617, 2744677921, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586912340, 2744677924, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group20_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040075864599, group20_pathWords53, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group20_pathWords53.checked 18040075864599 = true from checked_of_cells (cells := group20_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, none, some w431, some w807, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w72, none, some w62, some w659, none, none, none, none, none, some w66, none, none,
  none, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, some w2668, some w5819, some w1286,
  some w80, some w2764, none, none, some w183, some w121, some w15, none, some w1387, some w1573, some w85, some w204,
  none, none, none, some w158, some w111, none, some w2290, none, some w3068, none, none, none,
  none, none, some w264, some w168, some w1481, some w266, some w1345, some w1196, none, none, none, none,
  none, some w308, some w169, some w7903, some w1182, some w2128, none, none, none, none, none, none,
  some w336, some w174, none, some w1356, none, none, none, none, none, none, none, some w385,
  some w2213, some w2028, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w5576, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7764,
  none, none, none, none, some w5501, some w6877, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3380, some w2875,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5503
]
private def group20_pathWords54 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 0, 517983196705, 581519514145, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 27182929953, 32366679585, 36946859553,
  40926266145, 43827755041, 0, 0, 14049315234, 18630611730, 23211909906, 0, 32373949794,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32373892419, 0, 41381487939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32366470740, 36946650708, 39479440980, 45507551540, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36342240069, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 40837006695, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43628516409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1134065185, 0, 0, 0,
  0, 2587121185, 2838779425, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557878580, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739233417
]⟩

private def group20_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040075864615, group20_pathWords54, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group20_pathWords54.checked 18040075864615 = true from checked_of_cells (cells := group20_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, none, some w59, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w265, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w254, none, none, some w456,
  none, none, none, some w158, some w111, none, some w2674, some w2170, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1374, some w1143, some w1345, some w165, none, none, none, none,
  none, some w191, some w21, some w9287, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9093,
  none, none, none, none, some w2017, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2328
]
private def group20_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 0, 517983327265, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 0, 43914847554, 0, 0, 0, 18630613539, 23211909651, 0,
  32373884259, 36344965779, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32373880404, 36945606228, 39479440980, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36343226949, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164154913, 0, 0, 0,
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

private def group20_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040075866647, group20_pathWords55, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group20_pathWords55.checked 18040075866647 = true from checked_of_cells (cells := group20_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, none, some w627, some w807, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, none, some w62, some w659, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, some w2668, some w5816, some w526,
  some w80, some w2764, none, none, some w183, some w121, some w15, none, some w1619, some w1573, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, some w3068, none, none, none,
  none, none, some w264, some w168, some w1374, some w1143, some w1345, some w9402, none, none, none, none,
  none, some w308, some w169, none, some w11510, some w1603, none, none, none, none, none, none,
  some w336, some w174, none, some w1356, none, none, none, none, none, none, none, some w385,
  some w2213, some w2028, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w5576, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9093,
  none, none, none, none, some w7809, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11162, some w14836,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4549
]
private def group20_pathWords56 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 0, 508219267105, 581519514145, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 27182929953, 31763699745, 36344969761,
  40926266145, 43827755041, 0, 0, 14049315234, 18630611730, 23211909906, 0, 31763704194,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 41381487939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36945606228, 39479440980, 45501986388, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41381487429, 45417138021, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 40837006695, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43628516409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164154913, 0, 0, 0,
  0, 2587260961, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586342964, 2843883092, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719180681
]⟩

private def group20_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040075866663, group20_pathWords56, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group20_pathWords56.checked 18040075866663 = true from checked_of_cells (cells := group20_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, none, some w627, none, some w485, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, some w62, none, none, none, none, none, none, some w66, some w1405, none,
  some w1101, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w340, some w14, some w2668, some w12902, some w526,
  some w80, some w1275, none, none, some w183, some w359, some w15, none, some w1619, none, some w85, some w1349,
  none, none, none, some w1463, some w111, none, none, none, some w3068, none, none, none,
  none, none, some w264, some w168, none, none, some w584, some w326, none, none, none, none,
  none, some w308, some w169, some w4161, some w2547, some w2126, none, none, none, none, none, none,
  some w1847, some w174, none, some w1356, none, none, none, none, none, none, none, some w1979,
  some w2213, some w9401, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7771,
  some w9977, none, none, none, some w4122, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12495, none, none, none, some w17696, none,
  none, none, none, none, none, none, none, none, some w24782
]
private def group20_pathWords57 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 0, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 0, 662249698885, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18916942625, 23211909921, 27182929953, 31746332705, 36344969761,
  40926266145, 45507560225, 0, 0, 14049315234, 18916942610, 23211909906, 0, 31763704194,
  0, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 0, 41381487939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945605733, 41392043589, 43774408261, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 0, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 40837006695, 45501985895, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182308897, 1413126177, 0, 0,
  0, 2557887265, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450713396, 0, 0, 0, 2586342996, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586342981
]⟩

private def group20_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039002128935, group20_pathWords57, 3, [0, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group20_pathWords57.checked 18039002128935 = true from checked_of_cells (cells := group20_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w143, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w1973, some w1375,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, some w158, some w111, some w277, some w248, some w2170, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w284, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w23, none, some w1949, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, some w751, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6062, some w6859, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991
]
private def group20_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 508218087985, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 31763630385, 36344965681,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630613539, 23211909651, 27181681059,
  31763630499, 36344965779, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  2271560241, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2301785684, 2467460692, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184
]⟩

private def group20_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040075928087, group20_pathWords58, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group20_pathWords58.checked 18040075928087 = true from checked_of_cells (cells := group20_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w797, some w627, some w721, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w97, some w62, some w659, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w758,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, some w6902, some w5816, some w6136,
  some w80, some w7987, none, none, some w183, some w121, some w15, some w1550, some w1619, some w1199, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w2150, some w3068, some w13241, none, none,
  none, none, some w264, some w168, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w308, some w169, some w284, some w282, some w1100, none, none, none, none, none, none,
  some w336, some w174, some w1175, some w1356, none, none, none, none, none, none, none, some w385,
  some w2213, some w2028, none, none, none, none, none, none, none, none, some w6157, some w15451,
  none, none, none, none, none, none, none, none, none, some w5576, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  none, none, none, none, some w11143, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6859, some w3817,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14747
]
private def group20_pathWords59 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434926880545, 508219267105, 591149754145, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591146415700, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 27182860065, 31763699745, 36830537505,
  40926266145, 45420472097, 0, 0, 14049315234, 18630611730, 23211909906, 27182930034, 31763704194,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36946011459, 41381487939, 45502391619, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946650981, 41390606181, 45507285829, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40921805910, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 40837006695, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41393940264, 45420472104,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43628516409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 0, 0, 0,
  0, 2470799137, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2467460692, 2844205364, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2725663801
]⟩

private def group20_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040075928103, group20_pathWords59, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group20_pathWords59.checked 18040075928103 = true from checked_of_cells (cells := group20_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w994, some w627, some w807, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w426, some w62, some w1191, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, some w2668, some w5816, some w526,
  some w80, some w2764, none, none, some w183, some w121, some w15, some w1725, some w1619, some w1573, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, some w3068, none, none, none,
  none, none, some w264, some w168, none, some w1522, some w1921, some w2399, none, none, none, none,
  none, some w308, some w169, some w1218, some w282, some w9403, none, none, none, none, none, none,
  some w336, some w174, some w7952, some w1356, none, none, none, none, none, none, none, some w385,
  some w2213, some w2028, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w5576, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  none, none, none, some w250, some w2163, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14615, some w9144, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group20_pathWords60 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434923674145, 508219267105, 581519514145, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 27182929953, 31763699745, 36344969761,
  40926266145, 43827755041, 0, 0, 14049315234, 18630611730, 23211909906, 27182729634, 31763704194,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 41381487939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36945753684, 40837019220, 45502133844, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606501, 41390606181, 45501986661, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41381475414, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 40837006695, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43628516409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 0, 0, 0,
  2271560481, 2557891633, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2182313556, 2552460884, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group20_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040075993639, group20_pathWords60, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group20_pathWords60.checked 18040075993639 = true from checked_of_cells (cells := group20_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w4631, some w84, some w627, some w807, some w485, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, none,
  none, none, some w62, some w659, none, none, none, none, none, some w66, none, some w967,
  none, some w2314, none, none, none, none, none, none, some w74, none, some w260, some w4438,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w202, some w1216, some w5816, some w526,
  some w80, some w2764, none, none, some w183, some w121, some w203, some w1232, some w1619, some w1573, some w85, some w204,
  none, none, none, some w158, some w1120, some w1789, none, none, some w3068, none, none, none,
  none, none, some w264, some w168, none, none, some w1345, some w326, none, none, none, none,
  none, some w308, some w169, some w3282, some w1922, some w7985, none, none, none, none, none, none,
  some w336, some w174, some w7388, some w1356, none, none, none, none, none, none, none, some w385,
  some w2213, some w2028, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w5576, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w17713, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11146, some w5509, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w9154
]
private def group20_pathWords61 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371317184545, 434991899425, 508219267105, 581519514145, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 728031774565, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 662249698390, 726674207830, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 22675039009, 27186991905, 31763699745, 36344969761,
  40926266145, 43827755041, 0, 0, 14049315234, 18630611730, 22675038994, 27186991890, 31763704194,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 0, 41381487939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945741669, 41390606149, 45417137989, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 39479440470, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 40837006695, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43628516409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 2587129889, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2552312918, 2843882582, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719172489
]⟩

private def group20_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040076124711, group20_pathWords61, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group20_pathWords61.checked 18040076124711 = true from checked_of_cells (cells := group20_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2156, some w143, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w302, some w1973, some w11405,
  some w79, some w41, none, none, some w17, some w121, some w15, some w303, none, none, none, some w456,
  none, none, none, some w1052, some w111, some w1121, some w248, some w2170, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, none, some w1345, some w326, none, none, none, none,
  none, some w191, some w21, none, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w23, some w2025, some w15448, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w751, some w193, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7799, some w2018, none, none, none, none, none, none, none, none,
  none, some w4125
]
private def group20_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443793578545, 508218087985, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27238441761, 31763630385, 36327041329,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27238441746, 0,
  0, 0, 43914847554, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  31763630499, 36344965779, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390606166, 45417138006, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560241, 2557891617, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467448184,
  2735883640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067913
]⟩

private def group20_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040076386839, group20_pathWords62, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group20_pathWords62.checked 18040076386839 = true from checked_of_cells (cells := group20_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group20_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w11672, some w627, some w807, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, none, some w62, some w659, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, some w7512,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w116, some w14, some w302, some w5816, some w526,
  some w80, some w973, none, none, some w183, some w121, some w15, some w303, some w1619, some w1573, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, none, some w3068, none, none, none,
  none, none, some w1599, some w168, none, none, some w1345, some w326, none, none, none, none,
  none, some w308, some w169, none, some w282, some w1603, none, none, none, none, none, none,
  some w336, some w174, some w2025, some w1356, none, none, none, none, none, none, none, some w1521,
  some w2213, some w6185, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w5576, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4116,
  none, none, none, none, some w2738, some w12668, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4120, some w2802,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25028
]
private def group20_pathWords63 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 443794757665, 508219267105, 581519514145, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 728031774070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18630611745, 23211909921, 27238441761, 31763699745, 36344969761,
  40926266145, 45507494689, 0, 0, 14049315234, 18630611730, 23211909906, 27238441746, 31763704194,
  36344969634, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 0, 41381487939, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41390606166, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 40837006695, 45501985879, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43628516409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165529889, 0, 0, 0,
  0, 2557821729, 2739238945, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2468902484, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2726777913
]⟩

private def group20_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040076386855, group20_pathWords63, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group20_pathWords63.checked 18040076386855 = true from checked_of_cells (cells := group20_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch68 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group20_seed0, group20_seed1, group20_seed2, group20_seed3, group20_seed4, group20_seed5, group20_seed6, group20_seed7, group20_seed8, group20_seed9, group20_seed10, group20_seed11, group20_seed12, group20_seed13, group20_seed14, group20_seed15, group20_seed16, group20_seed17, group20_seed18, group20_seed19, group20_seed20, group20_seed21, group20_seed22, group20_seed23, group20_seed24, group20_seed25, group20_seed26, group20_seed27, group20_seed28, group20_seed29, group20_seed30, group20_seed31, group20_seed32, group20_seed33, group20_seed34, group20_seed35, group20_seed36, group20_seed37, group20_seed38, group20_seed39, group20_seed40, group20_seed41, group20_seed42, group20_seed43, group20_seed44, group20_seed45, group20_seed46, group20_seed47, group20_seed48, group20_seed49, group20_seed50, group20_seed51, group20_seed52, group20_seed53, group20_seed54, group20_seed55, group20_seed56, group20_seed57, group20_seed58, group20_seed59, group20_seed60, group20_seed61, group20_seed62, group20_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
