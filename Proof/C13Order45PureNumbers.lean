module
import all C13WidePentagonBudget

/-! Christian Hissibini, private. In order 45 the only unsaturated
pure-pentagon profile has five rims and a 10 by 10 terminal cut. -/
namespace Erdos556External.C13Order45PureNumbers

open C13WidePentagonBudget (widePack)
open C13Order44PureNumbers (gain sidesDebt)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

abbrev FiveAvailable (a b d : Nat) : Prop :=
  5≤a ∧ 2*(d/(a-4))+3≤b ∧ d/(a-4)+d/a+4≤b

def saving (a b p d : Nat) : Nat := max (gain (a-p)) (if FiveAvailable a b d then 4 else 0)

private def audit (t a b p q d : Nat) : Bool :=
  decide ((a+b=45-5*t ∧ a≤b ∧ b≤20 ∧ p≤a ∧ q≤b ∧ sidesDebt a b p q≤d ∧
      382≤a*b-d+widePack t+t*(2*(a+b)-saving a b p d-saving b a q d)) →
    t=5 ∧ a=10 ∧ b=10 ∧ p=6 ∧ q=6 ∧ d≤27)

private def onSide (t a : Nat) : Bool :=
  let b:=45-5*t-a
  if a≤b ∧ b≤20 then
    (List.range (a+1)).all (fun p=>(List.range (b+1)).all (fun q=>
      let lo:=sidesDebt a b p q
      let hi:=a*b+widePack t+2*(a+b)*t-382
      (List.range (hi+1-lo)).all (fun j=>audit t a b p q (j+lo))))
  else true

private theorem checked : ∀ t : Fin 10,3≤t.val → (List.range 21).all (onSide t.val)=true := by decide +kernel

theorem boundary (t a b p q d : Nat) (lower : 3≤t) (upper : t≤9)
    (size : a+b=45-5*t) (order : a≤b) (small : b≤20) (left : p≤a) (right : q≤b)
    (debt : sidesDebt a b p q≤d) (bounds : d≤a*b)
    (net : 382≤a*b-d+widePack t+t*(2*(a+b)-saving a b p d-saving b a q d)) :
    t=5 ∧ a=10 ∧ b=10 ∧ p=6 ∧ q=6 ∧ d≤27 := by
  have all := checked ⟨t,by omega⟩ lower
  have row := List.all_eq_true.mp all a (List.mem_range.mpr (by omega))
  unfold onSide at row
  rw [show 45-5*t-a=b by omega,ite_eq_left ⟨order,small⟩] at row
  have ps := List.all_eq_true.mp row p (List.mem_range.mpr (by omega))
  have qs := List.all_eq_true.mp ps q (List.mem_range.mpr (by omega))
  have monotone : t*(2*(a+b)-saving a b p d-saving b a q d)≤2*(a+b)*t := by
    rw [Nat.mul_comm (2*(a+b)) t]
    exact Nat.mul_le_mul_left _ (by omega)
  have hi : d≤a*b+widePack t+2*(a+b)*t-382 := by omega
  have interior := List.all_eq_true.mp qs (d-sidesDebt a b p q) (List.mem_range.mpr (by
    change d-sidesDebt a b p q<a*b+widePack t+2*(a+b)*t-382+1-sidesDebt a b p q
    omega))
  rw [show d-sidesDebt a b p q+sidesDebt a b p q=d by omega] at interior
  exact (of_decide_eq_true interior : _ → _) ⟨size,order,small,left,right,debt,net⟩

theorem lower_opposite (t a b : Nat) (lower : 3≤t) (upper : t≤9)
    (size : a+b=45-5*t) (order : a≤b) (small : b≤20)
    (coarse : 382≤a*b+widePack t+2*(a+b)*t) : 4≤a := by
  have bound : ∀ (t : Fin 10) (a b : Fin 21),3≤t.val → a.val+b.val=45-5*t.val →
      a.val≤b.val → 382≤a.val*b.val+widePack t.val+2*(a.val+b.val)*t.val → 4≤a.val := by decide +kernel
  exact bound ⟨t,by omega⟩ ⟨a,by omega⟩ ⟨b,by omega⟩ lower size order coarse

#print axioms boundary
#print axioms lower_opposite
end Erdos556External.C13Order45PureNumbers
