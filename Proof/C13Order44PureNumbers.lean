module
import all C13Order44TwoNumbers
import Mathlib.Data.Fintype.Pi

/-! Christian Hissibini, private. Reflected scalar bounds for the order-44
partition into pentagons and a terminal bipartite graph. -/
namespace Erdos556External.C13Order44PureNumbers

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def pack (t : Nat) : Nat := 5*t+9*(t*(t-1)/2)+t/2
def low (b : Nat) : Nat := (b-4)/2+1
def sidesDebt (a b p q : Nat) : Nat :=
  let r := p*low b
  let s := q*low a
  max (max r s) (r+s-p*q)
def gain (healthy : Nat) : Nat := if 5≤healthy then healthy-1 else 0

private def audit (t a b p q : Nat) : Bool :=
  let m := a+b
  let d := sidesDebt a b p q
  let base := a*b+pack t+2*m*t
  let improved := a*b-d+pack t+t*(2*m-gain (a-p)-gain (b-q))
  decide ((a+b=44-5*t ∧ a≤b ∧ b≤20 ∧ p≤a ∧ q≤b ∧ d+377≤base ∧ 377≤improved) →
    (t=5 ∧ a=9 ∧ b=10 ∧ p=5 ∧ q=6) ∨ (t=6 ∧ a=7 ∧ b=7))

private def table (t : Nat) : Bool :=
  (List.range 21).all (fun a=>let b := 44-5*t-a
    (List.range (a+1)).all (fun p=>(List.range (min 20 b+1)).all (fun q=>audit t a b p q)))

private theorem checked : ∀ t : Fin 9,3≤t.val → table t.val=true := by decide +kernel

theorem profiles (t a b p q : Nat) (lower : 3≤t) (upper : t≤8)
    (size : a+b=44-5*t) (order : a≤b) (small : b≤20) (left : p≤a) (right : q≤b)
    (coarse : sidesDebt a b p q+377≤a*b+pack t+2*(a+b)*t)
    (refined : 377≤a*b-sidesDebt a b p q+pack t+
      t*(2*(a+b)-gain (a-p)-gain (b-q))) :
    (t=5 ∧ a=9 ∧ b=10 ∧ p=5 ∧ q=6) ∨ (t=6 ∧ a=7 ∧ b=7) := by
  have all := checked ⟨t,by omega⟩ lower
  unfold table at all
  have aa := List.all_eq_true.mp all a (List.mem_range.mpr (by omega))
  rw [show 44-5*t-a=b by omega] at aa
  have pp := List.all_eq_true.mp aa p (List.mem_range.mpr (by omega))
  have qq := List.all_eq_true.mp pp q (List.mem_range.mpr (by rw [Nat.min_eq_right small];omega))
  have row := of_decide_eq_true qq
  exact row ⟨size,order,small,left,right,coarse,refined⟩

theorem lower_opposite (t a b : Nat) (lower : 3≤t) (upper : t≤8)
    (size : a+b=44-5*t) (order : a≤b) (small : b≤20)
    (coarse : 377≤a*b+pack t+2*(a+b)*t) : 4≤a := by
  have bound : ∀ (t : Fin 9) (a b : Fin 21),3≤t.val → a.val+b.val=44-5*t.val →
      a.val≤b.val → 377≤a.val*b.val+pack t.val+2*(a.val+b.val)*t.val → 4≤a.val := by decide +kernel
  exact bound ⟨t,by omega⟩ ⟨a,by omega⟩ ⟨b,by omega⟩ lower size order coarse

#print axioms profiles
#print axioms lower_opposite
end Erdos556External.C13Order44PureNumbers
