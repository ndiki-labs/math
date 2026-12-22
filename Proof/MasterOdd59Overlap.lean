module
import all Erdos556External.OddCutBudgetArithmetic188

namespace Erdos556External.MasterOdd59Overlap
open OddCutBudgetArithmetic188
set_option autoImplicit false

theorem overlap_exceeds_defects (m a b : Nat) (fixed : m=29) (ha : a≤8) (hb : b≤8)
    (posA : 1≤a) (posB : 1≤b) : cap m a+cap m b<(m-a-b)^2+sumFloor m := by
  subst m
  have audit : ∀ u v : Fin 9, 1≤u.val → 1≤v.val →
      cap 29 u.val+cap 29 v.val<(29-u.val-v.val)^2+sumFloor 29 := by decide +kernel
  exact audit ⟨a,by omega⟩ ⟨b,by omega⟩ posA posB

#print axioms overlap_exceeds_defects
end Erdos556External.MasterOdd59Overlap
