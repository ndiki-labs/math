module
import all Erdos556External.InitialCoreConnectivity

/-! Numeric data of the final candidate C51 ramp. -/
namespace Erdos556External.C51RankedProfileData

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def caps : Array Nat := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1226, 1228, 1231, 1235, 1240, 1246, 1253, 1261, 1270, 1280, 1291, 1303, 1316, 1330, 1345, 1361, 1378, 1396, 1415, 1435, 1456, 1478, 1501, 1525, 1550, 1576, 1603, 1631, 1660, 1690, 1721, 1753, 1786, 1820, 1855, 1891, 1928, 1966, 2005, 2045, 2086, 2128, 2171, 2215, 2260, 2306, 2353, 2401, 2450, 2451, 2500, 2547, 2593, 2629, 2661, 2693, 2725, 2757, 2789, 2821, 2853, 2885, 2917, 2949, 2981, 3013, 3045, 3077, 3110, 3143, 3176, 3209, 3243, 3277, 3312, 3347, 3382, 3417, 3453, 3497, 3533, 3569, 3605, 3642, 3679, 3716, 3753, 3790, 3828, 3866, 3904, 3942, 3980, 4018, 4057, 4096, 4135, 4174, 4213, 4253, 4293, 4333, 4373, 4413, 4454, 4495, 4536, 4577, 4618, 4660, 4702, 4744, 4786, 4829, 4872, 4915, 4958, 5002, 5046, 5090, 5134, 5179, 5224, 5269, 5314, 5360, 5406, 5452, 5498, 5545, 5592, 5639, 5686, 5734, 5782, 5830, 5878, 5927, 5976, 6025, 6074, 6124, 6174, 6224, 6274, 6325, 6376, 6427, 6478, 6530, 6582]
private def degrees : Array Nat := #[50, 48, 47, 37, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 34, 34, 34, 34, 35, 35, 36, 36, 36, 36, 37, 45, 37, 37, 37, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 42, 42, 42, 42, 42, 43, 43, 43, 43, 44, 44, 44, 44, 45, 45, 45, 45, 46, 46, 46, 46, 47, 47, 47, 47, 48, 48, 48, 48, 49, 49, 49, 49, 50, 50, 50, 50, 51, 51, 51, 51, 52, 52, 52, 52, 53, 53]
private def linksData : Array Nat := #[26, 26, 26, 20, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 20, 21, 21, 21, 20, 20, 20, 21, 21, 20, 20, 20, 20, 21, 20, 20, 20, 21, 22, 23, 20, 21, 22, 23, 24, 21, 22, 23, 24, 26, 22, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24]
private def plainData : Array Nat := #[9, 11, 13, 14, 15, 15, 15, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 16, 16, 16, 16, 16, 16, 16, 16, 15, 15, 15, 15, 15, 15, 14, 14, 14, 15, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 23, 24, 24, 22, 23, 25, 25, 22, 23, 25, 25, 22, 23]

def ceiling (s : Nat) : Nat := caps[s]?.getD 0
def degree (s : Nat) : Nat := degrees[s-101]?.getD 0
def links (s : Nat) : Nat := linksData[s-101]?.getD 0
def plainThrough (s : Nat) : Nat := plainData[s-101]?.getD 0

theorem terminal : ceiling 201=6582 := by decide +kernel

private theorem monotoneStep (s : Fin 201) : ceiling s.val≤ceiling (s.val+1) := by
  have full : ∀ i : Fin 201, ceiling i.val≤ceiling (i.val+1) := by decide +kernel
  exact full s

theorem monotone {a b : Nat} (ordered : a≤b) (top : b≤201) : ceiling a≤ceiling b := by
  induction b with
  | zero => rw [show a=0 by omega]
  | succ b ih =>
    by_cases last : a=b+1
    · rw [last]
    exact (ih (by omega) (by omega)).trans (monotoneStep ⟨b,by omega⟩)

theorem rowSizes {s : Nat} (late : 104≤s) (top : s≤201) :
    links s≤s ∧ plainThrough s<links s ∧ links s≤degree s+1 := by
  have full : ∀ i : Fin 202,104 ≤ i.val →
      links i.val ≤ i.val ∧ plainThrough i.val<links i.val ∧ links i.val ≤ degree i.val+1 := by
    decide +kernel
  exact full ⟨s,by omega⟩ late

#print axioms terminal
#print axioms monotone
#print axioms rowSizes
end Erdos556External.C51RankedProfileData
