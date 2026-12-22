module
import all Erdos556External.OddCutBudgetArithmetic188

/-! The constants needed by the two-cut argument at half-length 22. -/
namespace Erdos556External.C45TwoCutNumbers

open OddCutBudgetArithmetic188
set_option autoImplicit false

def firstThreshold : Nat := 5192
def secondThreshold : Nat := 5101
def nearCap : Nat := 11*22^2+2*22+7

theorem total_eq : total 22=15576 := by decide +kernel

theorem dominant_eq : (32*22*22+4*22+2)/3=firstThreshold := by decide +kernel

theorem sum_floor_eq : sumFloor 22=10384 := by decide +kernel

theorem second_of_three {a b c : Nat} (partition : a+b+c=total 22)
    (first : a≤nearCap) (ordered : c≤b) : secondThreshold≤b := by
  rw [total_eq] at partition
  change a≤5375 at first
  change 5101≤b
  omega

private theorem regular {a b : Nat} (a0 : 2≤a) (b0 : 2≤b) (a1 : a≤6) (b1 : b≤6) :
    cap 22 a+cap 22 b < (22-a-b)^2+sumFloor 22 := by
  have table : ∀ u v : Fin 7,2≤u.val → 2≤v.val →
      cap 22 u.val+cap 22 v.val < (22-u.val-v.val)^2+sumFloor 22 := by decide +kernel
  exact table ⟨a,by omega⟩ ⟨b,by omega⟩ a0 b0

private theorem nearer {a : Nat} (nonzero : 2≤a) (small : a≤6) :
    nearCap+cap 22 a < (22-1-a)^2+sumFloor 22 := by
  have table : ∀ u : Fin 7,2≤u.val → nearCap+cap 22 u.val < (22-1-u.val)^2+sumFloor 22 := by
    decide +kernel
  exact table ⟨a,by omega⟩ nonzero

theorem overlap {a b left right : Nat} (a0 : 1≤a) (b0 : 1≤b) (a1 : a≤6) (b1 : b≤6)
    (l : left≤cap 22 a) (r : right≤cap 22 b)
    (nearL : a=1 → left≤nearCap) (nearR : b=1 → right≤nearCap) :
    left+right<(22-a-b)^2+sumFloor 22 := by
  by_cases nearA : a=1
  · by_cases nearB : b=1
    · rw [nearA,nearB]
      exact (Nat.add_le_add (nearL nearA) (nearR nearB)).trans_lt (by decide +kernel)
    rw [nearA]
    exact (Nat.add_le_add (nearL nearA) r).trans_lt (nearer (by omega) b1)
  by_cases nearB : b=1
  · have raised := (Nat.add_le_add (nearR nearB) l).trans_lt (nearer (by omega) a1)
    have swap : 22-a-b=22-1-a := by omega
    rw [swap,Nat.add_comm left right]
    exact raised
  exact (Nat.add_le_add l r).trans_lt (regular (by omega) (by omega) a1 b1)

#print axioms second_of_three
#print axioms overlap
end Erdos556External.C45TwoCutNumbers
