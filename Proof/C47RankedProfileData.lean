module
import all Erdos556External.InitialCoreConnectivity

/-! Numeric data of the final candidate C47 ramp. -/
namespace Erdos556External.C47RankedProfileData

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def caps : Array Nat := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55,
  66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253,
  276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595,
  630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1036,
  1038, 1041, 1045, 1050, 1056, 1063, 1071, 1080, 1090, 1101, 1113, 1126,
  1140, 1155, 1171, 1188, 1206, 1225, 1245, 1266, 1288, 1311, 1335, 1360,
  1386, 1413, 1441, 1470, 1500, 1531, 1563, 1596, 1630, 1665, 1701, 1738,
  1776, 1815, 1855, 1896, 1938, 1981, 2025, 2070, 2071, 2107, 2144, 2181,
  2212, 2242, 2272, 2302, 2332, 2362, 2392, 2422, 2452, 2482, 2512, 2542,
  2572, 2602, 2633, 2664, 2696, 2728, 2760, 2792, 2825, 2858, 2891, 2924,
  2957, 2990, 3024, 3058, 3092, 3126, 3160, 3195, 3230, 3265, 3300, 3335,
  3371, 3407, 3443, 3479, 3515, 3552, 3589, 3626, 3663, 3700, 3738, 3776,
  3814, 3852, 3890, 3929, 3968, 4007, 4046, 4085, 4125, 4165, 4205, 4245,
  4286, 4327, 4368, 4409, 4451, 4493, 4535, 4577, 4620, 4663, 4706, 4749,
  4793, 4837, 4881, 4925, 4970, 5015, 5060, 5105, 5151, 5197, 5243, 5289,
  5336, 5383, 5430, 5477, 5525, 5573]
private def degrees : Array Nat := #[37, 38, 38, 32, 31, 31, 31, 31, 31, 31, 31, 31,
  31, 31, 31, 31, 31, 32, 32, 33, 33, 33, 33, 34,
  34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 36, 36,
  36, 36, 36, 37, 37, 37, 37, 37, 38, 38, 38, 38,
  38, 39, 39, 39, 39, 39, 40, 40, 40, 40, 40, 41,
  41, 41, 41, 42, 42, 42, 42, 43, 43, 43, 43, 44,
  44, 44, 44, 45, 45, 45, 45, 46, 46, 46, 46, 47,
  47, 47, 47, 48, 48, 48, 48, 49, 49]
private def linksData : Array Nat := #[16, 15, 16, 18, 19, 19, 19, 19, 19, 21, 21, 21,
  21, 21, 22, 22, 22, 21, 21, 19, 19, 19, 20, 18,
  18, 19, 19, 19, 20, 18, 18, 19, 19, 21, 18, 19,
  19, 19, 20, 18, 18, 19, 20, 22, 18, 19, 20, 22,
  24, 19, 20, 22, 24, 25, 20, 22, 24, 25, 25, 22,
  24, 25, 25, 22, 24, 25, 25, 22, 24, 25, 25, 22,
  24, 25, 25, 22, 24, 25, 25, 22, 24, 25, 25, 22,
  24, 25, 25, 22, 24, 25, 25, 22, 24]
private def plainData : Array Nat := #[0, 0, 0, 12, 13, 13, 14, 14, 14, 14, 15, 15,
  15, 15, 15, 15, 15, 15, 14, 14, 14, 14, 14, 14,
  14, 14, 13, 13, 13, 13, 12, 12, 13, 13, 13, 13,
  13, 13, 13, 14, 14, 14, 14, 14, 15, 15, 15, 15,
  16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17,
  18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19,
  20, 20, 20, 20, 20, 20, 21, 21, 22, 22, 22, 21,
  23, 24, 24, 21, 23, 24, 24, 21, 23]

def ceiling (s : Nat) : Nat := caps[s]?.getD 0
def degree (s : Nat) : Nat := degrees[s-93]?.getD 0
def links (s : Nat) : Nat := linksData[s-93]?.getD 0
def plainThrough (s : Nat) : Nat := plainData[s-93]?.getD 0

theorem terminal : ceiling 185=5573 := by decide +kernel

private theorem monotoneStep (s : Fin 185) : ceiling s.val≤ceiling (s.val+1) := by
  have full : ∀ i : Fin 185, ceiling i.val≤ceiling (i.val+1) := by decide +kernel
  exact full s

theorem monotone {a b : Nat} (ordered : a≤b) (top : b≤185) : ceiling a≤ceiling b := by
  induction b with
  | zero => rw [show a=0 by omega]
  | succ b ih =>
    by_cases last : a=b+1
    · rw [last]
    exact (ih (by omega) (by omega)).trans (monotoneStep ⟨b,by omega⟩)

theorem rowSizes {s : Nat} (late : 96≤s) (top : s≤185) :
    links s≤s ∧ plainThrough s<links s ∧ links s≤degree s+1 := by
  have full : ∀ i : Fin 186,96 ≤ i.val →
      links i.val ≤ i.val ∧ plainThrough i.val<links i.val ∧ links i.val ≤ degree i.val+1 := by
    decide +kernel
  exact full ⟨s,by omega⟩ late

#print axioms terminal
#print axioms monotone
#print axioms rowSizes
end Erdos556External.C47RankedProfileData
