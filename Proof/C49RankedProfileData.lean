module
import all Erdos556External.InitialCoreConnectivity

/-! Numeric data of the final candidate C49 ramp. -/
namespace Erdos556External.C49RankedProfileData

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def caps : Array Nat := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1129, 1131, 1134, 1138, 1143, 1149, 1156, 1164, 1173, 1183, 1194, 1206, 1219, 1233, 1248, 1264, 1281, 1299, 1318, 1338, 1359, 1381, 1404, 1428, 1453, 1479, 1506, 1534, 1563, 1593, 1624, 1656, 1689, 1723, 1758, 1794, 1831, 1869, 1908, 1948, 1989, 2031, 2074, 2118, 2163, 2209, 2256, 2257, 2299, 2339, 2379, 2413, 2445, 2477, 2509, 2540, 2571, 2602, 2633, 2664, 2695, 2726, 2757, 2788, 2819, 2850, 2881, 2913, 2946, 2979, 3012, 3046, 3080, 3114, 3149, 3184, 3219, 3254, 3289, 3325, 3361, 3397, 3433, 3469, 3505, 3541, 3577, 3614, 3651, 3688, 3725, 3762, 3800, 3838, 3876, 3914, 3952, 3991, 4030, 4069, 4108, 4148, 4188, 4228, 4268, 4308, 4348, 4389, 4430, 4471, 4512, 4554, 4596, 4638, 4680, 4723, 4766, 4809, 4852, 4896, 4940, 4984, 5028, 5073, 5118, 5163, 5208, 5254, 5300, 5346, 5392, 5439, 5486, 5533, 5580, 5628, 5676, 5724, 5772, 5821, 5870, 5919, 5968, 6018, 6068]
private def degrees : Array Nat := #[43, 41, 41, 35, 33, 33, 33, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 34, 34, 34, 35, 35, 35, 36, 36, 36, 36, 36, 37, 37, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41, 42, 42, 42, 42, 43, 43, 43, 43, 44, 44, 44, 44, 45, 45, 45, 45, 46, 46, 46, 46, 47, 47, 47, 47, 48, 48, 48, 48, 49, 49, 49, 49, 50, 50, 50, 50, 51, 51]
private def linksData : Array Nat := #[20, 20, 20, 19, 19, 19, 19, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 21, 21, 21, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 19, 19, 20, 21, 22, 19, 19, 21, 22, 24, 19, 20, 22, 24, 19, 20, 22, 24, 26, 26, 22, 24, 26, 26, 22, 24, 26, 26, 22, 24, 26, 26, 22, 24, 26, 26, 22, 24, 26, 26, 22, 24, 26, 26, 22, 24, 26, 26, 22, 24, 26, 26, 22, 24, 26, 26, 22, 24]
private def plainData : Array Nat := #[7, 10, 12, 13, 13, 14, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 15, 15, 15, 15, 15, 15, 15, 15, 14, 14, 14, 14, 14, 13, 13, 13, 14, 14, 14, 13, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 23, 23, 23, 21, 23, 24, 25, 21, 23, 25, 25, 21, 23]

def ceiling (s : Nat) : Nat := caps[s]?.getD 0
def degree (s : Nat) : Nat := degrees[s-97]?.getD 0
def links (s : Nat) : Nat := linksData[s-97]?.getD 0
def plainThrough (s : Nat) : Nat := plainData[s-97]?.getD 0

theorem terminal : ceiling 193=6068 := by decide +kernel

private theorem monotoneStep (s : Fin 193) : ceiling s.val≤ceiling (s.val+1) := by
  have full : ∀ i : Fin 193, ceiling i.val≤ceiling (i.val+1) := by decide +kernel
  exact full s

theorem monotone {a b : Nat} (ordered : a≤b) (top : b≤193) : ceiling a≤ceiling b := by
  induction b with
  | zero => rw [show a=0 by omega]
  | succ b ih =>
    by_cases last : a=b+1
    · rw [last]
    exact (ih (by omega) (by omega)).trans (monotoneStep ⟨b,by omega⟩)

theorem rowSizes {s : Nat} (late : 100≤s) (top : s≤193) :
    links s≤s ∧ plainThrough s<links s ∧ links s≤degree s+1 := by
  have full : ∀ i : Fin 194,100 ≤ i.val →
      links i.val ≤ i.val ∧ plainThrough i.val<links i.val ∧ links i.val ≤ degree i.val+1 := by
    decide +kernel
  exact full ⟨s,by omega⟩ late

#print axioms terminal
#print axioms monotone
#print axioms rowSizes
end Erdos556External.C49RankedProfileData
