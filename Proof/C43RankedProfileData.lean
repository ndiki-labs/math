module
import all Erdos556External.InitialCoreConnectivity

/-! Numeric data of the final candidate C43 ramp. -/
namespace Erdos556External.C43RankedProfileData

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def caps : Array Nat := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55,
  66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253,
  276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595,
  630, 666, 703, 741, 780, 820, 861, 862, 864, 867, 871, 876,
  882, 889, 897, 906, 916, 927, 939, 952, 966, 981, 997, 1014,
  1032, 1051, 1071, 1092, 1114, 1137, 1161, 1186, 1212, 1239, 1267, 1296,
  1326, 1357, 1389, 1422, 1456, 1491, 1527, 1564, 1602, 1641, 1681, 1722,
  1723, 1757, 1791, 1821, 1849, 1877, 1905, 1933, 1961, 1989, 2017, 2045,
  2073, 2101, 2129, 2157, 2185, 2214, 2243, 2272, 2301, 2331, 2361, 2391,
  2421, 2451, 2481, 2511, 2542, 2573, 2604, 2635, 2666, 2698, 2730, 2762,
  2794, 2826, 2859, 2892, 2925, 2958, 2991, 3025, 3059, 3093, 3127, 3162,
  3197, 3232, 3267, 3302, 3338, 3374, 3410, 3446, 3483, 3520, 3557, 3594,
  3631, 3669, 3707, 3745, 3783, 3822, 3861, 3900, 3939, 3979, 4019, 4059,
  4099, 4140, 4181, 4222, 4263, 4305, 4347, 4389, 4431, 4474, 4517, 4560,
  4603, 4647]
private def degrees : Array Nat := #[35, 35, 31, 29, 29, 29, 29, 29, 29, 29, 29, 29,
  29, 29, 29, 29, 30, 30, 30, 30, 31, 31, 31, 31,
  31, 31, 31, 32, 32, 32, 32, 32, 33, 33, 33, 33,
  33, 34, 34, 34, 34, 34, 35, 35, 35, 35, 36, 36,
  36, 36, 36, 37, 37, 37, 37, 38, 38, 38, 38, 38,
  39, 39, 39, 39, 40, 40, 40, 40, 41, 41, 41, 41,
  42, 42, 42, 42, 43, 43, 43, 43, 44, 44, 44, 44,
  45]
private def linksData : Array Nat := #[16, 15, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18,
  18, 19, 19, 19, 18, 18, 18, 19, 18, 18, 18, 18,
  19, 19, 20, 18, 18, 19, 20, 21, 18, 18, 20, 21,
  22, 18, 20, 21, 22, 23, 20, 21, 22, 23, 20, 21,
  22, 23, 24, 21, 22, 23, 24, 21, 22, 23, 24, 25,
  22, 23, 24, 25, 22, 23, 24, 25, 22, 23, 24, 25,
  22, 23, 24, 25, 22, 23, 24, 25, 22, 23, 24, 25,
  22]
private def plainData : Array Nat := #[0, 0, 10, 11, 12, 12, 13, 13, 13, 13, 13, 14,
  14, 14, 14, 13, 13, 13, 13, 13, 13, 13, 13, 12,
  12, 12, 12, 12, 11, 12, 12, 12, 12, 12, 12, 13,
  13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 15, 15,
  15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17,
  17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19,
  20, 20, 20, 20, 21, 22, 22, 22, 21, 22, 23, 23,
  21]

def ceiling (s : Nat) : Nat := caps[s]?.getD 0
def degree (s : Nat) : Nat := degrees[s-85]?.getD 0
def links (s : Nat) : Nat := linksData[s-85]?.getD 0
def plainThrough (s : Nat) : Nat := plainData[s-85]?.getD 0

theorem terminal : ceiling 169=4647 := by decide +kernel

private theorem monotoneStep (s : Fin 169) : ceiling s.val≤ceiling (s.val+1) := by
  have full : ∀ i : Fin 169, ceiling i.val≤ceiling (i.val+1) := by decide +kernel
  exact full s

theorem monotone {a b : Nat} (ordered : a≤b) (top : b≤169) : ceiling a≤ceiling b := by
  induction b with
  | zero => rw [show a=0 by omega]
  | succ b ih =>
    by_cases last : a=b+1
    · rw [last]
    exact (ih (by omega) (by omega)).trans (monotoneStep ⟨b,by omega⟩)

theorem rowSizes {s : Nat} (late : 87≤s) (top : s≤169) :
    links s≤s ∧ plainThrough s<links s ∧ links s≤degree s+1 := by
  have full : ∀ i : Fin 170,87 ≤ i.val →
      links i.val ≤ i.val ∧ plainThrough i.val<links i.val ∧ links i.val ≤ degree i.val+1 := by
    decide +kernel
  exact full ⟨s,by omega⟩ late

#print axioms terminal
#print axioms monotone
#print axioms rowSizes
end Erdos556External.C43RankedProfileData
