module
import all Erdos556External.InitialCoreConnectivity

/-! Numeric data of the final candidate C43 ramp. -/
namespace Erdos556External.C41RankedProfileData

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def caps : Array Nat := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55,
  66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253,
  276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595,
  630, 666, 703, 741, 780, 781, 783, 786, 790, 795, 801, 808,
  816, 825, 835, 846, 858, 871, 885, 900, 916, 933, 951, 970,
  990, 1011, 1033, 1056, 1080, 1105, 1131, 1158, 1186, 1215, 1245, 1276,
  1308, 1341, 1375, 1410, 1446, 1483, 1521, 1560, 1561, 1591, 1619, 1648,
  1677, 1703, 1729, 1755, 1781, 1807, 1834, 1861, 1888, 1915, 1942, 1969,
  1997, 2025, 2053, 2081, 2109, 2137, 2166, 2195, 2224, 2253, 2282, 2311,
  2341, 2371, 2401, 2431, 2461, 2491, 2522, 2553, 2584, 2615, 2646, 2678,
  2710, 2742, 2774, 2807, 2840, 2873, 2906, 2939, 2973, 3007, 3041, 3075,
  3110, 3145, 3180, 3215, 3250, 3286, 3322, 3358, 3394, 3431, 3468, 3505,
  3542, 3580, 3618, 3656, 3694, 3733, 3772, 3811, 3850, 3890, 3930, 3970,
  4010, 4051, 4092, 4133, 4174, 4216]
private def degrees : Array Nat := #[31, 29, 30, 30, 27, 27, 27, 27, 27, 28, 28, 28,
  28, 28, 28, 29, 29, 29, 29, 29, 29, 30, 30, 30,
  30, 30, 30, 31, 31, 31, 31, 31, 31, 32, 32, 32,
  32, 32, 33, 33, 33, 33, 34, 34, 34, 34, 34, 35,
  35, 35, 35, 36, 36, 36, 36, 36, 37, 37, 37, 37,
  38, 38, 38, 38, 39, 39, 39, 39, 40, 40, 40, 40,
  41, 41, 41, 41, 42, 42, 42, 42, 43]
private def linksData : Array Nat := #[16, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18,
  18, 18, 18, 18, 18, 18, 18, 18, 19, 18, 18, 18,
  18, 19, 20, 18, 18, 18, 20, 21, 22, 18, 19, 21,
  22, 23, 19, 21, 22, 23, 19, 21, 22, 23, 24, 21,
  22, 23, 24, 21, 22, 23, 24, 25, 22, 23, 24, 25,
  22, 23, 24, 25, 22, 23, 24, 25, 22, 23, 24, 25,
  22, 23, 24, 25, 22, 23, 24, 25, 22]
private def plainData : Array Nat := #[6, 8, 9, 10, 11, 11, 12, 12, 12, 12, 13, 13,
  13, 13, 13, 13, 13, 12, 12, 12, 12, 12, 12, 11,
  11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12,
  13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14,
  15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16,
  17, 17, 17, 17, 17, 17, 18, 18, 19, 19, 19, 19,
  20, 21, 21, 21, 21, 22, 22, 22, 21]

def ceiling (s : Nat) : Nat := caps[s]?.getD 0
def degree (s : Nat) : Nat := degrees[s-81]?.getD 0
def links (s : Nat) : Nat := linksData[s-81]?.getD 0
def plainThrough (s : Nat) : Nat := plainData[s-81]?.getD 0

theorem terminal : ceiling 161=4216 := by decide +kernel

private theorem monotoneStep (s : Fin 161) : ceiling s.val≤ceiling (s.val+1) := by
  have full : ∀ i : Fin 161, ceiling i.val≤ceiling (i.val+1) := by decide +kernel
  exact full s

theorem monotone {a b : Nat} (ordered : a≤b) (top : b≤161) : ceiling a≤ceiling b := by
  induction b with
  | zero => rw [show a=0 by omega]
  | succ b ih =>
    by_cases last : a=b+1
    · rw [last]
    exact (ih (by omega) (by omega)).trans (monotoneStep ⟨b,by omega⟩)

theorem rowSizes {s : Nat} (late : 81≤s) (top : s≤161) :
    links s≤s ∧ plainThrough s<links s ∧ links s≤degree s+1 := by
  have full : ∀ i : Fin 162,81 ≤ i.val →
      links i.val ≤ i.val ∧ plainThrough i.val<links i.val ∧ links i.val ≤ degree i.val+1 := by
    decide +kernel
  exact full ⟨s,by omega⟩ late

#print axioms terminal
#print axioms monotone
#print axioms rowSizes
end Erdos556External.C41RankedProfileData
