module
import all Odd35LocalAccounting

namespace Erdos556External.Odd35LocalRoute
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
set_option autoImplicit false
universe u v

def atIndex {α : Type u} (fallback : α) (order : List (α)) (i : Nat) : α :=
  order[i]?.getD fallback

def Chain {α : Type u} (fallback : α) (order : List (α))
    (edge : α→α→Prop) : Prop :=
  order.Nodup ∧ ∀ i : Fin (order.length-1),
    edge (atIndex fallback order i.val) (atIndex fallback order (i.val+1))

instance {α : Type u} [DecidableEq α] (fallback : α) (order : List (α))
    (edge : α→α→Prop) [∀ i j,Decidable (edge i j)] : Decidable (Chain fallback order edge) := by
  unfold Chain
  infer_instance

def Detour {α : Type u} {q : Nat} (first last : α) (order : List (α))
    (edge : α→α→Prop) : Prop :=
  q+2≤order.length ∧ order.length≤q+3 ∧ atIndex first order 0=first ∧
    atIndex first order (order.length-1)=last ∧ Chain first order edge

instance {α : Type u} [DecidableEq α] {q : Nat} (first last : α) (order : List (α))
    (edge : α→α→Prop) [∀ i j,Decidable (edge i j)] :
    Decidable (Detour (q:=q) first last order edge) := by
  unfold Detour
  infer_instance

theorem injective {α : Type u} {m : Nat} (fallback : α) (order : List (α))
    (size : order.length=m) (distinct : order.Nodup) :
    Function.Injective (fun i : Fin m=>atIndex fallback order i.val) := by
  intro i j equal
  apply Fin.ext
  have iLt : i.val<order.length := by omega
  have jLt : j.val<order.length := by omega
  have same : order[i.val]=order[j.val] := by
    simpa only [atIndex,getElem?_pos order i.val iLt,getElem?_pos order j.val jLt,
      Option.getD_some] using equal
  exact distinct.eq_of_getElem_eq iLt jLt same

theorem extend {V : Type u} {α : Type v} {p q : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (Q : Path G.Adj (q+1)) (label : α→V) (once : Function.Injective label)
    (away : ∀ i j,P.vertex i≠label j) (first last : α)
    (start : label first=Q.vertex 0) (finish : label last=Q.vertex ⟨q,by omega⟩)
    (order : List (α)) (edge : α→α→Prop)
    (correct : Detour (q:=q) first last order edge)
    (physical : ∀ i j,edge i j→G.Adj (label i) (label j)) :
    OutsideExtension P Q := by
  obtain ⟨lo,hi,head,tail,nodup,steps⟩ := correct
  let d := order.length-(q+1)
  have degreeLo : 1≤d := by dsimp [d];omega
  have degreeHi : d≤2 := by dsimp [d];omega
  have sz : order.length=q+d+1 := by dsimp [d];omega
  let vertex (i : Fin (q+d+1)) := label (atIndex first order i.val)
  have step (i : Fin (q+d)) : G.Adj (vertex i.castSucc) (vertex i.succ) :=
    physical _ _ (steps ⟨i.val,by have := i.isLt;omega⟩)
  let T : Path G.Adj (q+d+1) := ⟨vertex,once.comp (injective first order sz nodup),step⟩
  refine ⟨d,degreeLo,degreeHi,T,?_ ,?_,fun i j=>away i _⟩
  · change label (atIndex first order 0)=Q.vertex 0
    rwa [head]
  change label (atIndex first order (q+d))=Q.vertex ⟨q,by omega⟩
  have eq : q+d=order.length-1 := by omega
  rwa [eq,tail]

theorem carrier {V : Type u} {α : Type v} (G : SimpleGraph V)
    (label : α→V) (once : Function.Injective label) (fallback : α)
    (order : List (α)) (edge : α→α→Prop)
    (correct : Chain fallback order edge) (physical : ∀ i j,edge i j→G.Adj (label i) (label j))
    (n : Nat) (size : order.length=n+1) :
    ∃ S : Path G.Adj (n+1),∀ i : Fin (n+1),S.vertex i=label (atIndex fallback order i.val) := by
  let vertex (i : Fin (n+1)) := label (atIndex fallback order i.val)
  have step (i : Fin n) : G.Adj (vertex i.castSucc) (vertex i.succ) :=
    physical _ _ (correct.2 ⟨i.val,by have := i.isLt;omega⟩)
  exact ⟨⟨vertex,once.comp (injective fallback order size correct.1),step⟩,fun _=>rfl⟩

#print axioms extend
end Erdos556External.Odd35LocalRoute
