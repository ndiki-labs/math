module
import all C13Order45OppositeRoutes
import all C13Order44PureNumbers

/-! Christian Hissibini, private. Scalar envelopes for the actual
order-45 terminal cut after two pentagons. -/
namespace Erdos556External.C13Order45TwoNumbers

open C13Order44PureNumbers (gain sidesDebt)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def firstRow (a b p q d : Nat) : Bool :=
  decide ((sidesDebt a b p q≤d ∧
      382≤a*b-d+20+2*(70-gain (a-p)-gain (b-q))) → d≤26)

private def firstTable : Bool :=
  (List.range 18).all (fun a=>let b:=35-a
    if 15≤a then (List.range (a+1)).all (fun p=>
      (List.range (b+1)).all (fun q=>(List.range 307).all (firstRow a b p q))) else true)

private theorem firstCheck : firstTable=true := by decide +kernel

theorem defects_at_most_26 (a b p q d : Nat) (size : a+b=35) (order : a≤b)
    (bCap : b≤20) (left : p≤a) (right : q≤b) (defects : d≤a*b)
    (minimum : sidesDebt a b p q≤d)
    (net : 382≤a*b-d+20+2*(70-gain (a-p)-gain (b-q))) : d≤26 := by
  have row := List.all_eq_true.mp firstCheck a (List.mem_range.mpr (by omega))
  rw [show 35-a=b by omega,ite_eq_left (show 15≤a by omega)] at row
  have ps := List.all_eq_true.mp row p (List.mem_range.mpr (by omega))
  have qs := List.all_eq_true.mp ps q (List.mem_range.mpr (by omega))
  have bound : ∀ a b : Fin 21,a.val+b.val=35 → a.val≤b.val → a.val*b.val≤306 := by decide +kernel
  have dCap : d≤306 := defects.trans (bound ⟨a,by omega⟩ ⟨b,by omega⟩ size order)
  have check := List.all_eq_true.mp qs d (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true check : _ → d≤26) ⟨minimum,net⟩

def debt5 (p q : Nat) : Nat := max (max (5*p) (5*q)) (5*p+5*q-p*q)

private def lastTable : Bool :=
  (List.range 18).all (fun a=>let b:=35-a
    if 15≤a then (List.range 6).all (fun p=>(List.range 6).all (fun q=>
      decide (debt5 p q≤26 → a*b-debt5 p q+20+2*(max (a-p) (b-q)+1+2*(p+q))<382))) else true)

private theorem lastCheck : lastTable=true := by decide +kernel

theorem final (a b p q : Nat) (size : a+b=35) (order : a≤b) (bCap : b≤20) (debt : debt5 p q≤26) :
    a*b-debt5 p q+20+2*(max (a-p) (b-q)+1+2*(p+q))<382 := by
  have individual := (max_le_iff.mp (max_le_iff.mp debt).1)
  have pFit : p≤5 := by omega
  have qFit : q≤5 := by omega
  have row := List.all_eq_true.mp lastCheck a (List.mem_range.mpr (by omega))
  rw [show 35-a=b by omega,ite_eq_left (show 15≤a by omega)] at row
  have ps := List.all_eq_true.mp row p (List.mem_range.mpr (by omega))
  have qs := List.all_eq_true.mp ps q (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true qs : _ → _) debt

#print axioms defects_at_most_26
#print axioms final
end Erdos556External.C13Order45TwoNumbers
