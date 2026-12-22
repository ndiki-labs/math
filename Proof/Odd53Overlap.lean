module
import all Erdos556External.OddCutBudgetArithmetic188

namespace Erdos556External.Odd53Overlap
open OddCutBudgetArithmetic188
set_option autoImplicit false

theorem overlap_exceeds_defects (m a b : Nat) (fixed : m=26) (ha : a≤7) (hb : b≤7)
    (posA : 1≤a) (posB : 1≤b) (away : a≠1 ∨ b≠1) : cap m a+cap m b<(m-a-b)^2+sumFloor m := by
  subst m
  have audit : ∀ u v : Fin 8, 1≤u.val → 1≤v.val → (u.val≠1 ∨ v.val≠1) →
      cap 26 u.val+cap 26 v.val<(26-u.val-v.val)^2+sumFloor 26 := by decide +kernel
  exact audit ⟨a,by omega⟩ ⟨b,by omega⟩ posA posB away

#print axioms overlap_exceeds_defects
end Erdos556External.Odd53Overlap
