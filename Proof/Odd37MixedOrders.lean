module
import all Erdos556External.ExactLongDetours

namespace Erdos556External.Odd37MixedOrders
set_option autoImplicit false
set_option maxRecDepth 8192

def rowIndex (r : Fin 4) : Fin 10 := if r=0 then 1 else if r=1 then 3 else if r=2 then 7 else 8

def oneWay (atFour : Bool) (r s : Fin 4) (x y : Fin 10) : Prop :=
  (x.val+1=y.val ∧ y.val<7) ∨
  (x=2 ∧ y.val<7 ∧ y≠2) ∨
  (x=1 ∧ y.val<7 ∧ y.val%2=0) ∨
  (x=7 ∧ y.val<7 ∧ y.val%2=0) ∨
  (x=8 ∧ (y=0 ∨ y=2 ∨ y=(if atFour then 4 else 6))) ∨
  (x=9 ∧ (y=rowIndex r ∨ y=rowIndex s))

def permitted (atFour : Bool) (r s : Fin 4) (x y : Fin 10) : Prop :=
  oneWay atFour r s x y ∨ oneWay atFour r s y x

private instance (atFour : Bool) (r s : Fin 4) (x y : Fin 10) :
    Decidable (permitted atFour r s x y) := by unfold permitted oneWay;infer_instance

private def orders : Nat → List (Fin 10)
  | 1 => [0,1,9,3,2,4,5,6]
  | 2 => [0,1,9,7,2,4,5,6]
  | 3 => [0,1,9,8,2,4,5,6]
  | 6 => [0,1,2,4,3,9,7,6]
  | 7 => [0,1,4,3,9,8,2,6]
  | 11 => [0,1,2,4,8,9,7,6]
  | 17 => [0,1,9,3,2,4,5,6]
  | 18 => [0,1,9,7,2,4,5,6]
  | 19 => [0,1,9,8,2,4,5,6]
  | 22 => [0,1,2,4,3,9,7,6]
  | 23 => [0,1,2,4,3,9,8,6]
  | 27 => [0,1,2,4,7,9,8,6]
  | _ => []

private def index (atFour : Bool) (r s : Fin 4) : Nat :=
  (if atFour then 0 else 16)+4*r.val+s.val

private def atIndex (xs : List (Fin 10)) (i : Nat) : Fin 10 := xs[i]?.getD 0

private def fits (atFour : Bool) (r s : Fin 4) (xs : List (Fin 10)) : Prop :=
  xs.length=8 ∧ xs.Nodup ∧ atIndex xs 0=0 ∧ atIndex xs 7=6 ∧
    ∀ k : Fin 7,permitted atFour r s (atIndex xs k.val) (atIndex xs (k.val+1))

private instance (atFour : Bool) (r s : Fin 4) (xs : List (Fin 10)) :
    Decidable (fits atFour r s xs) := by unfold fits;infer_instance

private theorem checked : ∀ (atFour : Bool) (r s : Fin 4),r < s →
    fits atFour r s (orders (index atFour r s)) := by decide +kernel

theorem choose (atFour : Bool) {r s : Fin 4} (different : r<s) :
    ∃ order : Fin 8→Fin 10, Function.Injective order ∧ order 0=0 ∧ order 7=6 ∧
      ∀ k : Fin 7,permitted atFour r s (order k.castSucc) (order k.succ) := by
  let xs := orders (index atFour r s)
  obtain ⟨size,nod,start,finish,steps⟩ := checked atFour r s different
  let order (i : Fin 8) := atIndex xs i.val
  have inj : Function.Injective order := by
    intro a b same
    have aFits : a.val<xs.length := by have top:=a.isLt;change xs.length=8 at size;omega
    have bFits : b.val<xs.length := by have top:=b.isLt;change xs.length=8 at size;omega
    apply Fin.ext
    apply nod.eq_of_getElem_eq aFits bFits
    simpa only [order,atIndex,getElem?_pos xs a.val aFits,getElem?_pos xs b.val bFits,
      Option.getD_some] using same
  exact ⟨order,inj,start,finish,steps⟩

#print axioms choose
end Erdos556External.Odd37MixedOrders
