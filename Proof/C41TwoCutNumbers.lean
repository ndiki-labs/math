module
import all Erdos556External.OddCutBudgetArithmetic188

/-! The constants needed by the two-cut argument at half-length 20. -/
namespace Erdos556External.C41TwoCutNumbers

open OddCutBudgetArithmetic188
set_option autoImplicit false

def firstThreshold : Nat := 4294
def secondThreshold : Nat := 4217
def nearCap : Nat := 11*20^2+2*20+7

theorem total_eq : total 20=12880 := by decide +kernel

theorem dominant_eq : (32*20*20+4*20+2)/3=firstThreshold := by decide +kernel

theorem sum_floor_eq : sumFloor 20=8587 := by decide +kernel

theorem second_of_three {a b c : Nat} (partition : a+b+c=total 20)
    (first : a≤nearCap) (ordered : c≤b) : secondThreshold≤b := by
  rw [total_eq] at partition
  change a≤4447 at first
  change 4217≤b
  omega

private theorem regular {a b : Nat} (a0 : 2≤a) (b0 : 2≤b) (a1 : a≤6) (b1 : b≤6)
    (ordinary : a≠2 ∨ b≠2) :
    cap 20 a+cap 20 b < (20-a-b)^2+sumFloor 20 := by
  have table : ∀ u v : Fin 7,2≤u.val → 2≤v.val → (u.val≠2 ∨ v.val≠2) →
      cap 20 u.val+cap 20 v.val < (20-u.val-v.val)^2+sumFloor 20 := by decide +kernel
  exact table ⟨a,by omega⟩ ⟨b,by omega⟩ a0 b0 ordinary

private theorem nearer {a : Nat} (nonzero : 2≤a) (small : a≤6) :
    nearCap+cap 20 a < (20-1-a)^2+sumFloor 20 := by
  have table : ∀ u : Fin 7,2≤u.val → nearCap+cap 20 u.val < (20-1-u.val)^2+sumFloor 20 := by
    decide +kernel
  exact table ⟨a,by omega⟩ nonzero

theorem overlap {a b left right : Nat} (a0 : 1≤a) (b0 : 1≤b) (a1 : a≤6) (b1 : b≤6)
    (l : left≤cap 20 a) (r : right≤cap 20 b)
    (nearL : a=1 → left≤nearCap) (nearR : b=1 → right≤nearCap)
    (ordinary : a≠2 ∨ b≠2) :
    left+right<(20-a-b)^2+sumFloor 20 := by
  by_cases nearA : a=1
  · by_cases nearB : b=1
    · rw [nearA,nearB]
      exact (Nat.add_le_add (nearL nearA) (nearR nearB)).trans_lt (by decide +kernel)
    rw [nearA]
    exact (Nat.add_le_add (nearL nearA) r).trans_lt (nearer (by omega) b1)
  by_cases nearB : b=1
  · have raised := (Nat.add_le_add (nearR nearB) l).trans_lt (nearer (by omega) a1)
    have swap : 20-a-b=20-1-a := by omega
    rw [swap,Nat.add_comm left right]
    exact raised
  exact (Nat.add_le_add l r).trans_lt (regular (by omega) (by omega) a1 b1 ordinary)

#print axioms second_of_three
#print axioms overlap
end Erdos556External.C41TwoCutNumbers
