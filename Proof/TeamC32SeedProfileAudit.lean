module
import Mathlib.Data.Nat.Choose.Basic

/-! Arithmetic audit for an exploratory C32 profile. Its geometric
requirements are given by the separate profile data. -/
namespace Erdos556External.TeamC32SeedProfileAudit

private def caps : Array Nat := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 466, 468, 471, 475, 480, 486, 493, 501, 510, 520, 531, 543, 556, 570, 585, 601, 618, 636, 655, 675, 696, 718, 741, 765, 790, 816, 843, 871, 900, 930, 945, 962, 984, 1007, 1030, 1053, 1076, 1099, 1123, 1147, 1171, 1195, 1219, 1243, 1267, 1292, 1317, 1342, 1367, 1392, 1417, 1442, 1467, 1492, 1517, 1542, 1567, 1592, 1617, 1642, 1667, 1692, 1717, 1742, 1767, 1792, 1817, 1842, 1867, 1893, 1919, 1945, 1971, 1998, 2025, 2052, 2079, 2107, 2135, 2163, 2191, 2220, 2249, 2278, 2307, 2337, 2367, 2397, 2427, 2458, 2489, 2520, 2551, 2583]
private def degrees : Array Nat := #[23, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 28, 28, 28, 28, 29, 29, 29, 29, 30, 30, 30, 30, 31, 31, 31, 31, 32, 32, 32, 32, 33]

def stock (s : Nat) : Nat := degrees[s-64]?.getD 0

theorem start : caps[62]?.getD 0=945 ∧ caps[63]?.getD 0=962 := by decide +kernel

theorem schedule :
    ∀ s : Fin 126,64≤s.val →
      caps[s.val-1]?.getD 0+(stock s.val-1)≤caps[s.val]?.getD 0 := by
  decide +kernel

theorem raw_margin :
    ∀ s : Fin 126,64≤s.val →
      s.val+4≤4*stock s.val := by
  decide +kernel

theorem terminal :
    caps[125]?.getD 0=2583 ∧ 2583<(Nat.choose 125 2+2)/3 := by decide +kernel

#print axioms start
#print axioms schedule
#print axioms raw_margin
#print axioms terminal
end Erdos556External.TeamC32SeedProfileAudit
