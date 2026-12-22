module
import all Erdos556External.OddCutBudgetArithmetic188

/-! The constants needed by the two-cut argument at half-length 24. -/
namespace Erdos556External.C49TwoCutNumbers

open OddCutBudgetArithmetic188
set_option autoImplicit false

def firstThreshold : Nat := 6176
def secondThreshold : Nat := 6069
def nearCap : Nat := 11*24^2+2*24+7

theorem total_eq : total 24=18528 := by decide +kernel

theorem dominant_eq : (32*24*24+4*24+2)/3=firstThreshold := by decide +kernel

theorem sum_floor_eq : sumFloor 24=2*firstThreshold := by decide +kernel

theorem second_of_three {a b c : Nat} (partition : a+b+c=total 24)
    (first : a≤nearCap) (ordered : c≤b) : secondThreshold≤b := by
  rw [total_eq] at partition
  change a≤6391 at first
  change 6069≤b
  omega

private theorem regular {a b : Nat} (a0 : 2≤a) (b0 : 2≤b) (a1 : a≤6) (b1 : b≤6) :
    cap 24 a+cap 24 b < (24-a-b)^2+sumFloor 24 := by
  have table : ∀ u v : Fin 7,2≤u.val → 2≤v.val →
      cap 24 u.val+cap 24 v.val < (24-u.val-v.val)^2+sumFloor 24 := by decide +kernel
  exact table ⟨a,by omega⟩ ⟨b,by omega⟩ a0 b0

private theorem nearer {a : Nat} (nonzero : 1≤a) (small : a≤6) :
    nearCap+cap 24 a < (24-1-a)^2+sumFloor 24 := by
  have table : ∀ u : Fin 7,1≤u.val → nearCap+cap 24 u.val < (24-1-u.val)^2+sumFloor 24 := by
    decide +kernel
  exact table ⟨a,by omega⟩ nonzero

theorem overlap {a b left right : Nat} (a0 : 1≤a) (b0 : 1≤b) (a1 : a≤6) (b1 : b≤6)
    (l : left≤cap 24 a) (r : right≤cap 24 b)
    (nearL : a=1 → left≤nearCap) (nearR : b=1 → right≤nearCap) :
    left+right<(24-a-b)^2+sumFloor 24 := by
  by_cases nearA : a=1
  · rw [nearA]
    exact (Nat.add_le_add (nearL nearA) r).trans_lt (nearer b0 b1)
  by_cases nearB : b=1
  · have raised := (Nat.add_le_add (nearR nearB) l).trans_lt (nearer a0 a1)
    have swap : 24-a-b=24-1-a := by omega
    rw [swap,Nat.add_comm left right]
    exact raised
  exact (Nat.add_le_add l r).trans_lt (regular (by omega) (by omega) a1 b1)

#print axioms second_of_three
#print axioms overlap
end Erdos556External.C49TwoCutNumbers
