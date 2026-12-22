module
import all Erdos556External.InitialCoreConnectivity

/-! Numeric data of the final candidate C43 ramp. -/
namespace Erdos556External.C39RankedProfileData

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def caps : Array Nat := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55,
  66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253,
  276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595,
  630, 666, 703, 704, 706, 709, 713, 718, 724, 731, 739, 748,
  758, 769, 781, 794, 808, 823, 839, 856, 874, 893, 913, 934,
  956, 979, 1003, 1028, 1054, 1081, 1109, 1138, 1168, 1199, 1231, 1264,
  1298, 1333, 1369, 1406, 1407, 1435, 1462, 1490, 1518, 1544, 1569, 1594,
  1619, 1644, 1669, 1694, 1720, 1746, 1772, 1798, 1825, 1852, 1879, 1906,
  1933, 1961, 1989, 2017, 2045, 2073, 2101, 2130, 2159, 2188, 2217, 2246,
  2275, 2305, 2335, 2365, 2395, 2425, 2456, 2487, 2518, 2549, 2580, 2612,
  2644, 2676, 2708, 2741, 2774, 2807, 2840, 2873, 2907, 2941, 2975, 3009,
  3044, 3079, 3114, 3149, 3184, 3220, 3256, 3292, 3328, 3365, 3402, 3439,
  3476, 3514, 3552, 3590, 3628, 3667, 3706, 3745, 3784, 3824]
private def degrees : Array Nat := #[29, 28, 29, 29, 27, 26, 26, 26, 26, 26, 26, 27,
  27, 27, 27, 28, 28, 28, 28, 28, 29, 29, 29, 29,
  29, 29, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31,
  31, 32, 32, 32, 32, 32, 33, 33, 33, 33, 34, 34,
  34, 34, 34, 35, 35, 35, 35, 36, 36, 36, 36, 36,
  37, 37, 37, 37, 38, 38, 38, 38, 39, 39, 39, 39,
  40, 40, 40, 40, 41]
private def linksData : Array Nat := #[16, 18, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18,
  18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18,
  18, 18, 18, 18, 18, 18, 18, 21, 18, 18, 18, 21,
  22, 18, 18, 21, 22, 23, 18, 21, 22, 23, 18, 21,
  22, 23, 24, 21, 22, 23, 24, 21, 22, 23, 24, 25,
  22, 23, 24, 25, 22, 23, 24, 25, 22, 23, 24, 25,
  22, 23, 24, 25, 22]
private def plainData : Array Nat := #[6, 8, 9, 10, 11, 11, 11, 12, 12, 12, 12, 12,
  12, 12, 12, 12, 12, 12, 12, 11, 11, 11, 11, 11,
  11, 10, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12,
  13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14,
  15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16,
  16, 17, 17, 17, 18, 18, 18, 18, 20, 20, 20, 20,
  21, 21, 21, 21, 21]

def ceiling (s : Nat) : Nat := caps[s]?.getD 0
def degree (s : Nat) : Nat := degrees[s-77]?.getD 0
def links (s : Nat) : Nat := linksData[s-77]?.getD 0
def plainThrough (s : Nat) : Nat := plainData[s-77]?.getD 0

theorem terminal : ceiling 153=3824 := by decide +kernel

private theorem monotoneStep (s : Fin 153) : ceiling s.val≤ceiling (s.val+1) := by
  have full : ∀ i : Fin 153, ceiling i.val≤ceiling (i.val+1) := by decide +kernel
  exact full s

theorem monotone {a b : Nat} (ordered : a≤b) (top : b≤153) : ceiling a≤ceiling b := by
  induction b with
  | zero => rw [show a=0 by omega]
  | succ b ih =>
    by_cases last : a=b+1
    · rw [last]
    exact (ih (by omega) (by omega)).trans (monotoneStep ⟨b,by omega⟩)

theorem rowSizes {s : Nat} (late : 77≤s) (top : s≤153) :
    links s≤s ∧ plainThrough s<links s ∧ links s≤degree s+1 := by
  have full : ∀ i : Fin 154,77 ≤ i.val →
      links i.val ≤ i.val ∧ plainThrough i.val<links i.val ∧ links i.val ≤ degree i.val+1 := by
    decide +kernel
  exact full ⟨s,by omega⟩ late

#print axioms terminal
#print axioms monotone
#print axioms rowSizes
end Erdos556External.C39RankedProfileData
