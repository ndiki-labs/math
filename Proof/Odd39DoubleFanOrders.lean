module
import Mathlib.Combinatorics.SimpleGraph.Paths

namespace Erdos556External.Odd39DoubleFanOrders

set_option autoImplicit false
set_option maxRecDepth 8192

def target : Fin 4 → Fin 10
  | ⟨0,_⟩ => 1
  | ⟨1,_⟩ => 3
  | ⟨2,_⟩ => 7
  | ⟨_,_⟩ => 8

def links (a b : Fin 4) (u v : Fin 10) : Prop :=
  (u.val<6 ∧ v.val=u.val+1) ∨ (v.val<6 ∧ u.val=v.val+1) ∨
  (u.val≤6 ∧ u.val%2=0 ∧ (v=7 ∨ v=8)) ∨
  (v.val≤6 ∧ v.val%2=0 ∧ (u=7 ∨ u=8)) ∨
  (u=9 ∧ (v=target a ∨ v=target b)) ∨ (v=9 ∧ (u=target a ∨ u=target b))

private instance (a b : Fin 4) (u v : Fin 10) : Decidable (links a b u v) := by
  unfold links
  infer_instance

private def table : List (List (Fin 10)) := [
  [0,1,9,3,2,7,4,5,6],
  [0,1,9,7,2,3,4,5,6],
  [0,1,9,8,2,3,4,5,6],
  [0,1,2,3,9,7,4,5,6],
  [0,1,2,3,9,8,4,5,6],
  [0,1,2,3,4,7,9,8,6]
]

private def pick (p : List (Fin 10)) (i : Nat) : Fin 10 := p[i]?.getD 0

private def fits (a b : Fin 4) (p : List (Fin 10)) : Prop :=
  p.length=9 ∧ p.Nodup ∧ pick p 0=0 ∧ pick p 8=6 ∧
    ∀ i : Fin 8,links a b (pick p i.val) (pick p (i.val+1))

private instance (a b : Fin 4) (p : List (Fin 10)) : Decidable (fits a b p) := by
  unfold fits
  infer_instance

theorem choose (a b : Fin 4) (order : a<b) :
    ∃ f : Fin 9→Fin 10,Function.Injective f ∧ f 0=0 ∧ f 8=6 ∧
      ∀ i : Fin 8,links a b (f i.castSucc) (f i.succ) := by
  have cover : ∀ i j : Fin 4,i<j → table.any (fun p=>decide (fits i j p))=true := by decide +kernel
  obtain ⟨p,_,hit⟩ := List.any_eq_true.mp (cover a b order)
  obtain ⟨sz,unique,first,last,steps⟩ := (of_decide_eq_true hit : fits a b p)
  let f (i : Fin 9) := pick p i.val
  have injective : Function.Injective f := by
    intro i j eq
    apply Fin.ext
    have il : i.val<p.length := by omega
    have jl : j.val<p.length := by omega
    have same : p[i.val]=p[j.val] := by
      simpa only [f,pick,getElem?_pos p i.val il,getElem?_pos p j.val jl,Option.getD_some] using eq
    exact unique.eq_of_getElem_eq il jl same
  exact ⟨f,injective,first,last,steps⟩

#print axioms choose
end Erdos556External.Odd39DoubleFanOrders
