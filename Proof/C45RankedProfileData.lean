module
import all Erdos556External.InitialCoreConnectivity

/-! Numeric data of the final candidate C45 ramp. -/
namespace Erdos556External.C45RankedProfileData

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def caps : Array Nat := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55,
  66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253,
  276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595,
  630, 666, 703, 741, 780, 820, 861, 903, 946, 947, 949, 952,
  956, 961, 967, 974, 982, 991, 1001, 1012, 1024, 1037, 1051, 1066,
  1082, 1099, 1117, 1136, 1156, 1177, 1199, 1222, 1246, 1271, 1297, 1324,
  1352, 1381, 1411, 1442, 1474, 1507, 1541, 1576, 1612, 1649, 1687, 1726,
  1766, 1807, 1849, 1892, 1893, 1928, 1963, 1998, 2027, 2056, 2085, 2114,
  2143, 2172, 2201, 2230, 2259, 2288, 2317, 2346, 2376, 2406, 2436, 2466,
  2496, 2527, 2558, 2589, 2620, 2651, 2682, 2714, 2746, 2778, 2810, 2843,
  2876, 2909, 2942, 2975, 3009, 3043, 3077, 3111, 3146, 3181, 3216, 3251,
  3286, 3322, 3358, 3394, 3430, 3466, 3502, 3539, 3576, 3613, 3650, 3688,
  3726, 3764, 3802, 3840, 3878, 3917, 3956, 3995, 4034, 4074, 4114, 4154,
  4194, 4235, 4276, 4317, 4358, 4400, 4442, 4484, 4526, 4569, 4612, 4655,
  4698, 4742, 4786, 4830, 4874, 4919, 4964, 5009, 5054, 5100]
private def degrees : Array Nat := #[36, 36, 36, 30, 30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 31, 31, 31, 31, 31, 32, 32, 32, 32,
  32, 32, 33, 33, 33, 33, 34, 34, 34, 34, 34, 35,
  35, 35, 35, 36, 36, 36, 36, 36, 37, 37, 37, 37,
  37, 37, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39,
  40, 40, 40, 40, 41, 41, 41, 41, 42, 42, 42, 42,
  43, 43, 43, 43, 44, 44, 44, 44, 45, 45, 45, 45,
  46, 46, 46, 46, 47]
private def linksData : Array Nat := #[16, 15, 16, 18, 18, 18, 18, 18, 18, 18, 18, 18,
  19, 19, 20, 18, 18, 18, 19, 19, 18, 18, 18, 19,
  20, 20, 18, 18, 19, 19, 18, 18, 18, 19, 20, 18,
  18, 18, 20, 18, 18, 18, 20, 22, 18, 18, 20, 22,
  23, 24, 20, 22, 23, 24, 20, 22, 23, 24, 25, 25,
  23, 24, 25, 25, 23, 24, 25, 25, 23, 24, 25, 25,
  23, 24, 25, 25, 23, 24, 25, 25, 23, 24, 25, 25,
  23, 24, 25, 25, 23]
private def plainData : Array Nat := #[0, 0, 0, 11, 12, 13, 13, 13, 14, 14, 14, 14,
  14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 13, 13,
  13, 13, 13, 12, 12, 12, 13, 13, 13, 12, 13, 13,
  13, 13, 13, 13, 14, 14, 14, 14, 15, 15, 15, 15,
  15, 15, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17,
  17, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19,
  19, 19, 19, 20, 21, 21, 21, 21, 22, 22, 23, 23,
  22, 23, 24, 24, 22]

def ceiling (s : Nat) : Nat := caps[s]?.getD 0
def degree (s : Nat) : Nat := degrees[s-89]?.getD 0
def links (s : Nat) : Nat := linksData[s-89]?.getD 0
def plainThrough (s : Nat) : Nat := plainData[s-89]?.getD 0

theorem terminal : ceiling 177=5100 := by decide +kernel

private theorem monotoneStep (s : Fin 177) : ceiling s.val≤ceiling (s.val+1) := by
  have full : ∀ i : Fin 177, ceiling i.val≤ceiling (i.val+1) := by decide +kernel
  exact full s

theorem monotone {a b : Nat} (ordered : a≤b) (top : b≤177) : ceiling a≤ceiling b := by
  induction b with
  | zero => rw [show a=0 by omega]
  | succ b ih =>
    by_cases last : a=b+1
    · rw [last]
    exact (ih (by omega) (by omega)).trans (monotoneStep ⟨b,by omega⟩)

theorem rowSizes {s : Nat} (late : 92≤s) (top : s≤177) :
    links s≤s ∧ plainThrough s<links s ∧ links s≤degree s+1 := by
  have full : ∀ i : Fin 178,92 ≤ i.val →
      links i.val ≤ i.val ∧ plainThrough i.val<links i.val ∧ links i.val ≤ degree i.val+1 := by
    decide +kernel
  exact full ⟨s,by omega⟩ late

#print axioms terminal
#print axioms monotone
#print axioms rowSizes
end Erdos556External.C45RankedProfileData
