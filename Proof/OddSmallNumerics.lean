module
import all OddSmallNumbers
namespace Erdos556External.OddSmallSelection
open OddCutBudgetArithmetic188
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def limit (m a : Nat) := if a≤2 then top m else min (top m) (cap m a)

theorem max_limit (m a : Nat) : limit m a≤top m := by
  unfold limit
  split
  · exact Nat.le_refl _
  exact Nat.min_le_left _ _

theorem distant_rows {m a : Nat} (lo : 12≤m) (hi : m≤19) (small : 3≤a) (big : a≤5) :
    (6*m+1-a)^2/4+(5*m+a-1)+(Nat.choose (2*m) 2+Nat.choose (a+1) 2)≤limit m a := by
  have all : ∀ n : Fin 20,12≤n.val→∀ j : Fin 6,3≤j.val→
      (6*n.val+1-j.val)^2/4+(5*n.val+j.val-1)+(Nat.choose (2*n.val) 2+Nat.choose (j.val+1) 2)≤
        limit n.val j.val := by decide +kernel
  exact all ⟨m,by omega⟩ lo ⟨a,by omega⟩ small

theorem strict {m a d : Nat} (lo : 14≤m) (hi : m≤19) (first : 1≤a) (endA : a≤5)
    (other : 1≤d) (endD : d≤5) :
    limit m a+limit m d < (m+1-a-d)^2+sumFloor m := by
  have all : ∀ n : Fin 20, 14 ≤ n.val → ∀ i j : Fin 6, 1 ≤ i.val → 1 ≤ j.val →
      limit n.val i.val+limit n.val j.val < (n.val+1-i.val-j.val)^2+sumFloor n.val :=
    by decide +kernel
  exact all ⟨m,by omega⟩ lo ⟨a,by omega⟩ ⟨d,by omega⟩ first other

#print axioms strict
end Erdos556External.OddSmallSelection
