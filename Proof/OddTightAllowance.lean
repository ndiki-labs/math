module
import all Erdos556External.ExteriorBlockReduction
import Mathlib.Data.Nat.Choose.Basic
namespace Erdos556External.OddTightBlocks
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def oddCap (m s : Nat) : Nat :=
  if s≤2*m then Nat.choose s 2 else max (s*s/4)
    (max (Nat.choose m 2+m*(s-m)) (Nat.choose (2*m-1) 2+2*(s-2*m+1)))

def width (m : Nat) := if 12≤m then 6*m-1 else 6*m
def floor : Nat → Nat
  | 10 => 1067
  | 11 => 1294
  | 12 => 1512
  | 13 => 1780
  | 14 => 2070
  | 15 => 2382
  | _ => 0

def cost (m s : Nat) : Nat :=
  if 8*m+1-s≤2*m-1 then Nat.choose (8*m+1-s+1) 2 else
    Nat.choose (2*m) 2+Nat.choose (8*m+1-s-(2*m-1)+1) 2

def main : Nat → Array Nat
  | 10 => #[0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 191, 193, 196, 200, 205, 211, 218, 226, 235, 245, 256, 268, 281, 295, 310, 326, 343, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576, 600, 625, 650, 676, 702, 729, 756, 784, 812, 841, 870, 871, 873, 876, 880, 885, 891, 898, 906, 915, 925, 936, 948, 961, 975, 990, 1006, 1023, 1041, 1060, 1061, 1063, 1066]
  | 11 => #[0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 232, 234, 237, 241, 246, 252, 259, 267, 276, 286, 297, 309, 322, 336, 351, 367, 384, 402, 421, 441, 462, 484, 506, 529, 552, 576, 600, 625, 650, 676, 702, 729, 756, 784, 812, 841, 870, 900, 930, 961, 992, 1024, 1056, 1057, 1059, 1062, 1066, 1071, 1077, 1084, 1092, 1101, 1111, 1122, 1134, 1147, 1161, 1176, 1192, 1209, 1227, 1246, 1266, 1287, 1288, 1290, 1293]
  | 12 => #[0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 277, 279, 282, 286, 291, 297, 304, 312, 321, 331, 342, 354, 367, 381, 396, 412, 429, 447, 466, 486, 507, 529, 552, 576, 600, 625, 650, 676, 702, 729, 756, 784, 812, 841, 870, 900, 930, 961, 992, 1024, 1056, 1089, 1122, 1156, 1190, 1225, 1226, 1228, 1231, 1235, 1240, 1246, 1253, 1261, 1270, 1280, 1291, 1303, 1316, 1330, 1345, 1361, 1378, 1396, 1415, 1435, 1456, 1478, 1501, 1502, 1504, 1507, 1511]
  | 13 => #[0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 326, 328, 331, 335, 340, 346, 353, 361, 370, 380, 391, 403, 416, 430, 445, 461, 478, 496, 515, 535, 556, 578, 601, 625, 650, 676, 702, 729, 756, 784, 812, 841, 870, 900, 930, 961, 992, 1024, 1056, 1089, 1122, 1156, 1190, 1225, 1260, 1296, 1332, 1369, 1406, 1444, 1445, 1447, 1450, 1454, 1459, 1465, 1472, 1480, 1489, 1499, 1510, 1522, 1535, 1549, 1564, 1580, 1597, 1615, 1634, 1654, 1675, 1697, 1720, 1744, 1769, 1770, 1772, 1775, 1779]
  | 14 => #[0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 379, 381, 384, 388, 393, 399, 406, 414, 423, 433, 444, 456, 469, 483, 498, 514, 531, 549, 568, 588, 609, 631, 654, 678, 703, 729, 756, 784, 812, 841, 870, 900, 930, 961, 992, 1024, 1056, 1089, 1122, 1156, 1190, 1225, 1260, 1296, 1332, 1369, 1406, 1444, 1482, 1521, 1560, 1600, 1640, 1681, 1682, 1684, 1687, 1691, 1696, 1702, 1709, 1717, 1726, 1736, 1747, 1759, 1772, 1786, 1801, 1817, 1834, 1852, 1871, 1891, 1912, 1934, 1957, 1981, 2006, 2032, 2059, 2060, 2062, 2065, 2069]
  | 15 => #[0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 436, 438, 441, 445, 450, 456, 463, 471, 480, 490, 501, 513, 526, 540, 555, 571, 588, 606, 625, 645, 666, 688, 711, 735, 760, 786, 813, 841, 870, 900, 930, 961, 992, 1024, 1056, 1089, 1122, 1156, 1190, 1225, 1260, 1296, 1332, 1369, 1406, 1444, 1482, 1521, 1560, 1600, 1640, 1681, 1722, 1764, 1806, 1849, 1892, 1936, 1937, 1939, 1942, 1946, 1951, 1957, 1964, 1972, 1981, 1991, 2002, 2014, 2027, 2041, 2056, 2072, 2089, 2107, 2126, 2146, 2167, 2189, 2212, 2236, 2261, 2287, 2314, 2342, 2371, 2372, 2374, 2377, 2381]
  | _ => #[]
def side : Nat → Array Nat
  | 10 => #[0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 191, 193, 196]
  | 11 => #[0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 232, 234, 237]
  | 12 => #[0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 277, 279, 282]
  | 13 => #[0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 326, 328, 331]
  | 14 => #[0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 379, 381, 384]
  | 15 => #[0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 436, 438, 441]
  | _ => #[]

def allowance (m : Nat) (a : Bool) (t : Nat) := (if a then main m else side m)[t]?.getD 0
def span (m : Nat) (a : Bool) := if a then 8*m else 2*m+2
def height (m : Nat) (a : Bool) := if a then width m-1 else 8*m+1


private theorem gate_10_false :
    ∀ t i : Fin (span 10 false+1), 1 ≤ i.val → i.val≤t.val → i.val+1≤height 10 false →
    oddCap 10 (i.val+1)+allowance 10 false (t.val-i.val)≤allowance 10 false t.val := by decide +kernel
private theorem gate_10_true :
    ∀ t i : Fin (span 10 true+1), 1 ≤ i.val → i.val≤t.val → i.val+1≤height 10 true →
    oddCap 10 (i.val+1)+allowance 10 true (t.val-i.val)≤allowance 10 true t.val := by decide +kernel
private theorem gate_11_false :
    ∀ t i : Fin (span 11 false+1), 1 ≤ i.val → i.val≤t.val → i.val+1≤height 11 false →
    oddCap 11 (i.val+1)+allowance 11 false (t.val-i.val)≤allowance 11 false t.val := by decide +kernel
private theorem gate_11_true :
    ∀ t i : Fin (span 11 true+1), 1 ≤ i.val → i.val≤t.val → i.val+1≤height 11 true →
    oddCap 11 (i.val+1)+allowance 11 true (t.val-i.val)≤allowance 11 true t.val := by decide +kernel
private theorem gate_12_false :
    ∀ t i : Fin (span 12 false+1), 1 ≤ i.val → i.val≤t.val → i.val+1≤height 12 false →
    oddCap 12 (i.val+1)+allowance 12 false (t.val-i.val)≤allowance 12 false t.val := by decide +kernel
private theorem gate_12_true :
    ∀ t i : Fin (span 12 true+1), 1 ≤ i.val → i.val≤t.val → i.val+1≤height 12 true →
    oddCap 12 (i.val+1)+allowance 12 true (t.val-i.val)≤allowance 12 true t.val := by decide +kernel
private theorem gate_13_false :
    ∀ t i : Fin (span 13 false+1), 1 ≤ i.val → i.val≤t.val → i.val+1≤height 13 false →
    oddCap 13 (i.val+1)+allowance 13 false (t.val-i.val)≤allowance 13 false t.val := by decide +kernel
private theorem gate_13_true :
    ∀ t i : Fin (span 13 true+1), 1 ≤ i.val → i.val≤t.val → i.val+1≤height 13 true →
    oddCap 13 (i.val+1)+allowance 13 true (t.val-i.val)≤allowance 13 true t.val := by decide +kernel
private theorem gate_14_false :
    ∀ t i : Fin (span 14 false+1), 1 ≤ i.val → i.val≤t.val → i.val+1≤height 14 false →
    oddCap 14 (i.val+1)+allowance 14 false (t.val-i.val)≤allowance 14 false t.val := by decide +kernel
private theorem gate_14_true :
    ∀ t i : Fin (span 14 true+1), 1 ≤ i.val → i.val≤t.val → i.val+1≤height 14 true →
    oddCap 14 (i.val+1)+allowance 14 true (t.val-i.val)≤allowance 14 true t.val := by decide +kernel
private theorem gate_15_false :
    ∀ t i : Fin (span 15 false+1), 1 ≤ i.val → i.val≤t.val → i.val+1≤height 15 false →
    oddCap 15 (i.val+1)+allowance 15 false (t.val-i.val)≤allowance 15 false t.val := by decide +kernel
private theorem gate_15_true :
    ∀ t i : Fin (span 15 true+1), 1 ≤ i.val → i.val≤t.val → i.val+1≤height 15 true →
    oddCap 15 (i.val+1)+allowance 15 true (t.val-i.val)≤allowance 15 true t.val := by decide +kernel

private theorem step (m : Nat) (lo : 10≤m) (hi : m≤15) (a : Bool) :
    ∀ t i : Fin (span m a+1), 1 ≤ i.val → i.val≤t.val → i.val+1≤height m a →
    oddCap m (i.val+1)+allowance m a (t.val-i.val)≤allowance m a t.val := by
  have cases : m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a
  · exact gate_10_false
  · exact gate_10_true
  · exact gate_11_false
  · exact gate_11_true
  · exact gate_12_false
  · exact gate_12_true
  · exact gate_13_false
  · exact gate_13_true
  · exact gate_14_false
  · exact gate_14_true
  · exact gate_15_false
  · exact gate_15_true

theorem monotone (m : Nat) (lo : 10≤m) (hi : m≤15) (a : Bool) :
    ∀ x y : Fin (span m a+1), x.val ≤ y.val → allowance m a x.val≤allowance m a y.val := by
  have ok : 2≤height m a := by
    have h : 6*m-1≤width m := by unfold width;split <;> omega
    cases a
    · change 2≤8*m+1;omega
    change 2≤width m-1;omega
  have inc (x y : Nat) (below : x≤y) (last : y≤span m a) :
      allowance m a x ≤ allowance m a y := by
    induction y with
    | zero => exact le_of_eq (congrArg (allowance m a) (by omega : x=0))
    | succ y ih =>
      by_cases equal : x=y+1
      · rw [equal]
      have steps : oddCap m (1+1)+allowance m a y ≤ allowance m a (y+1) :=
        step m lo hi a ⟨y+1,by omega⟩ ⟨1,by omega⟩ (by simp) (by simp) ok
      exact (ih (by omega) (by omega)).trans ((Nat.le_add_left _ _).trans steps)
  intro x y h
  exact inc _ _ h (by omega)

theorem targets (m : Nat) (lo : 10≤m) (hi : m≤15) :
    allowance m true (8*m)<floor m ∧
      ∀ b : Fin (8*m+2), width m≤b.val → allowance m false (8*m+1-b.val)=cost m b.val := by
  have cases : m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem packing {α : Type} (m : Nat) (lo : 10≤m) (hi : m≤15) (active : Bool)
    (L : List α) (cost value : α→Nat)
    (fits : (L.map cost).sum≤span m active)
    (levels : ∀ x∈L,1≤cost x ∧ cost x+1≤height m active ∧ value x≤oddCap m (cost x+1)) :
    (L.map value).sum≤allowance m active (L.map cost).sum := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    have ⟨nonzero,width,direct⟩ := levels a (by simp)
    have used : cost a+(rest.map cost).sum≤span m active := by simpa using fits
    have other := ih (by omega) (fun x hx=>levels x (List.mem_cons_of_mem a hx))
    let t : Fin (span m active+1) := ⟨cost a+(rest.map cost).sum,by omega⟩
    let i : Fin (span m active+1) := ⟨cost a,by omega⟩
    have step : oddCap m (cost a+1)+allowance m active (rest.map cost).sum≤
        allowance m active (cost a+(rest.map cost).sum) := by
      have check : oddCap m (i.val+1)+allowance m active (t.val-i.val)≤allowance m active t.val := by
        exact step m lo hi active t i nonzero (by dsimp [t,i];omega) width
      have difference : t.val-i.val=(rest.map cost).sum := by dsimp [t,i];omega
      rwa [difference] at check
    exact Nat.le_trans (Nat.add_le_add direct other) step


#print axioms packing
#print axioms targets
end Erdos556External.OddTightBlocks
