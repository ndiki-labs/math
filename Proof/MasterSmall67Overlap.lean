module
import all Erdos556External.OddCutBudgetArithmetic188

namespace Erdos556External.MasterSmall67Overlap
open OddCutBudgetArithmetic188
set_option autoImplicit false

theorem overlap_exceeds_defects (m a b : Nat) (fixed : m=33) (ha : a≤9) (hb : b≤9)
    (posA : 1≤a) (posB : 1≤b) : cap m a+cap m b<(m-a-b)^2+sumFloor m := by
  subst m
  have audit : ∀ u v : Fin 10, 1≤u.val → 1≤v.val →
      cap 33 u.val+cap 33 v.val<(33-u.val-v.val)^2+sumFloor 33 := by decide +kernel
  exact audit ⟨a,by omega⟩ ⟨b,by omega⟩ posA posB

#print axioms overlap_exceeds_defects
end Erdos556External.MasterSmall67Overlap
