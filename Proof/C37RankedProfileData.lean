module
import all Erdos556External.InitialCoreConnectivity

/-! Numeric data of the final candidate C43 ramp. -/
namespace Erdos556External.C37RankedProfileData

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def caps : Array Nat := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55,
  66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253,
  276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595,
  630, 631, 633, 636, 640, 645, 651, 658, 666, 675, 685, 696,
  708, 721, 735, 750, 766, 783, 801, 820, 840, 861, 883, 906,
  930, 955, 981, 1008, 1036, 1065, 1095, 1126, 1158, 1191, 1225, 1260,
  1261, 1288, 1314, 1341, 1368, 1394, 1419, 1444, 1469, 1494, 1519, 1544,
  1569, 1594, 1619, 1644, 1670, 1696, 1722, 1748, 1775, 1802, 1829, 1856,
  1883, 1911, 1939, 1967, 1995, 2023, 2051, 2079, 2107, 2136, 2165, 2194,
  2223, 2252, 2282, 2312, 2342, 2372, 2403, 2434, 2465, 2496, 2527, 2559,
  2591, 2623, 2655, 2687, 2720, 2753, 2786, 2819, 2852, 2886, 2920, 2954,
  2988, 3023, 3058, 3093, 3128, 3164, 3200, 3236, 3272, 3309, 3346, 3383,
  3420, 3458]
private def degrees : Array Nat := #[28, 27, 28, 28, 27, 26, 26, 26, 26, 26, 26, 26,
  26, 26, 26, 27, 27, 27, 27, 28, 28, 28, 28, 28,
  29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30,
  30, 31, 31, 31, 31, 32, 32, 32, 32, 32, 33, 33,
  33, 33, 33, 34, 34, 34, 34, 34, 35, 35, 35, 35,
  36, 36, 36, 36, 37, 37, 37, 37, 38, 38, 38, 38,
  39]
private def linksData : Array Nat := #[15, 17, 16, 16, 18, 18, 18, 18, 18, 18, 18, 18,
  18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18,
  18, 18, 18, 18, 18, 18, 18, 21, 18, 18, 18, 21,
  22, 18, 18, 21, 22, 18, 18, 21, 22, 23, 18, 21,
  22, 23, 24, 21, 22, 23, 24, 25, 22, 23, 24, 25,
  22, 23, 24, 25, 22, 23, 24, 25, 22, 23, 24, 25,
  22]
private def plainData : Array Nat := #[6, 7, 9, 10, 10, 11, 11, 11, 12, 12, 12, 12,
  12, 12, 12, 12, 12, 11, 11, 11, 11, 11, 11, 10,
  11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12,
  13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14,
  14, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16,
  17, 17, 17, 18, 19, 19, 19, 19, 20, 20, 20, 20,
  21]

def ceiling (s : Nat) : Nat := caps[s]?.getD 0
def degree (s : Nat) : Nat := degrees[s-73]?.getD 0
def links (s : Nat) : Nat := linksData[s-73]?.getD 0
def plainThrough (s : Nat) : Nat := plainData[s-73]?.getD 0

theorem terminal : ceiling 145=3458 := by decide +kernel

private theorem monotoneStep (s : Fin 145) : ceiling s.val≤ceiling (s.val+1) := by
  have full : ∀ i : Fin 145, ceiling i.val≤ceiling (i.val+1) := by decide +kernel
  exact full s

theorem monotone {a b : Nat} (ordered : a≤b) (top : b≤145) : ceiling a≤ceiling b := by
  induction b with
  | zero => rw [show a=0 by omega]
  | succ b ih =>
    by_cases last : a=b+1
    · rw [last]
    exact (ih (by omega) (by omega)).trans (monotoneStep ⟨b,by omega⟩)

theorem rowSizes {s : Nat} (late : 73≤s) (top : s≤145) :
    links s≤s ∧ plainThrough s<links s ∧ links s≤degree s+1 := by
  have full : ∀ i : Fin 146,73 ≤ i.val →
      links i.val ≤ i.val ∧ plainThrough i.val<links i.val ∧ links i.val ≤ degree i.val+1 := by
    decide +kernel
  exact full ⟨s,by omega⟩ late

#print axioms terminal
#print axioms monotone
#print axioms rowSizes
end Erdos556External.C37RankedProfileData
