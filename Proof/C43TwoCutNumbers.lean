module
import all Erdos556External.OddCutBudgetArithmetic188

/-! The constants needed by the two-cut argument at half-length 21. -/
namespace Erdos556External.C43TwoCutNumbers

open OddCutBudgetArithmetic188
set_option autoImplicit false

def firstThreshold : Nat := 4732
def secondThreshold : Nat := 4648
def nearCap : Nat := 11*21^2+2*21+7

theorem total_eq : total 21=14196 := by decide +kernel

theorem dominant_eq : (32*21*21+4*21+2)/3=firstThreshold := by decide +kernel

theorem sum_floor_eq : sumFloor 21=9464 := by decide +kernel

theorem second_of_three {a b c : Nat} (partition : a+b+c=total 21)
    (first : a≤nearCap) (ordered : c≤b) : secondThreshold≤b := by
  rw [total_eq] at partition
  change a≤4900 at first
  change 4648≤b
  omega

private theorem regular {a b : Nat} (a0 : 2≤a) (b0 : 2≤b) (a1 : a≤6) (b1 : b≤6)
    (ordinary : a≠2 ∨ b≠2) :
    cap 21 a+cap 21 b < (21-a-b)^2+sumFloor 21 := by
  have table : ∀ u v : Fin 7,2≤u.val → 2≤v.val → (u.val≠2 ∨ v.val≠2) →
      cap 21 u.val+cap 21 v.val < (21-u.val-v.val)^2+sumFloor 21 := by decide +kernel
  exact table ⟨a,by omega⟩ ⟨b,by omega⟩ a0 b0 ordinary

private theorem nearer {a : Nat} (nonzero : 2≤a) (small : a≤6) :
    nearCap+cap 21 a < (21-1-a)^2+sumFloor 21 := by
  have table : ∀ u : Fin 7,2≤u.val → nearCap+cap 21 u.val < (21-1-u.val)^2+sumFloor 21 := by
    decide +kernel
  exact table ⟨a,by omega⟩ nonzero

theorem overlap {a b left right : Nat} (a0 : 1≤a) (b0 : 1≤b) (a1 : a≤6) (b1 : b≤6)
    (l : left≤cap 21 a) (r : right≤cap 21 b)
    (nearL : a=1 → left≤nearCap) (nearR : b=1 → right≤nearCap)
    (twoL : a=2 → left+1≤cap 21 a) (twoR : b=2 → right+1≤cap 21 b) :
    left+right<(21-a-b)^2+sumFloor 21 := by
  by_cases nearA : a=1
  · by_cases nearB : b=1
    · rw [nearA,nearB]
      exact (Nat.add_le_add (nearL nearA) (nearR nearB)).trans_lt (by decide +kernel)
    rw [nearA]
    exact (Nat.add_le_add (nearL nearA) r).trans_lt (nearer (by omega) b1)
  by_cases nearB : b=1
  · have raised := (Nat.add_le_add (nearR nearB) l).trans_lt (nearer (by omega) a1)
    have swap : 21-a-b=21-1-a := by omega
    rw [swap,Nat.add_comm left right]
    exact raised
  by_cases two : a=2 ∧ b=2
  · obtain ⟨rfl,rfl⟩ := two
    have leftTwo := twoL rfl
    have rightTwo := twoR rfl
    have upper : cap 21 2=4877 := by decide
    have lower : (21-2-2)^2+sumFloor 21=9753 := by decide
    omega
  have ordinary : a≠2 ∨ b≠2 := by omega
  exact (Nat.add_le_add l r).trans_lt (regular (by omega) (by omega) a1 b1 ordinary)

#print axioms second_of_three
#print axioms overlap
end Erdos556External.C43TwoCutNumbers
