module
import all Erdos556External.OddCutBudgetArithmetic188

/-! The constants needed by the two-cut argument at half-length 23. -/
namespace Erdos556External.C47TwoCutNumbers

open OddCutBudgetArithmetic188
set_option autoImplicit false

def firstThreshold : Nat := 5674
def secondThreshold : Nat := 5574
def nearCap : Nat := 11*23^2+2*23+7

theorem total_eq : total 23=17020 := by decide +kernel

theorem dominant_eq : (32*23*23+4*23+2)/3=firstThreshold := by decide +kernel

theorem sum_floor_eq : sumFloor 23=11347 := by decide +kernel

theorem second_of_three {a b c : Nat} (partition : a+b+c=total 23)
    (first : a≤nearCap) (ordered : c≤b) : secondThreshold≤b := by
  rw [total_eq] at partition
  change a≤5872 at first
  change 5574≤b
  omega

private theorem regular {a b : Nat} (a0 : 2≤a) (b0 : 2≤b) (a1 : a≤6) (b1 : b≤6) :
    cap 23 a+cap 23 b < (23-a-b)^2+sumFloor 23 := by
  have table : ∀ u v : Fin 7,2≤u.val → 2≤v.val →
      cap 23 u.val+cap 23 v.val < (23-u.val-v.val)^2+sumFloor 23 := by decide +kernel
  exact table ⟨a,by omega⟩ ⟨b,by omega⟩ a0 b0

private theorem nearer {a : Nat} (nonzero : 1≤a) (small : a≤6) :
    nearCap+cap 23 a < (23-1-a)^2+sumFloor 23 := by
  have table : ∀ u : Fin 7,1≤u.val → nearCap+cap 23 u.val < (23-1-u.val)^2+sumFloor 23 := by
    decide +kernel
  exact table ⟨a,by omega⟩ nonzero

theorem overlap {a b left right : Nat} (a0 : 1≤a) (b0 : 1≤b) (a1 : a≤6) (b1 : b≤6)
    (l : left≤cap 23 a) (r : right≤cap 23 b)
    (nearL : a=1 → left≤nearCap) (nearR : b=1 → right≤nearCap) :
    left+right<(23-a-b)^2+sumFloor 23 := by
  by_cases nearA : a=1
  · rw [nearA]
    exact (Nat.add_le_add (nearL nearA) r).trans_lt (nearer b0 b1)
  by_cases nearB : b=1
  · have raised := (Nat.add_le_add (nearR nearB) l).trans_lt (nearer a0 a1)
    have swap : 23-a-b=23-1-a := by omega
    rw [swap,Nat.add_comm left right]
    exact raised
  exact (Nat.add_le_add l r).trans_lt (regular (by omega) (by omega) a1 b1)

#print axioms second_of_three
#print axioms overlap
end Erdos556External.C47TwoCutNumbers
