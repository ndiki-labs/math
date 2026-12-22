module
import Mathlib.Combinatorics.SimpleGraph.Paths

namespace Erdos556External.Odd39SingleFanOrders

set_option autoImplicit false
set_option maxRecDepth 8192

def links (h : Nat) (a b : Fin 4) (u v : Fin 8) : Prop :=
  (u.val<6 ∧ v.val=u.val+1) ∨ (v.val<6 ∧ u.val=v.val+1) ∨
  (u.val≤6 ∧ v.val≤6 ∧ u≠v ∧
    (u.val=h+1 ∨ u.val=h+2 ∨ v.val=h+1 ∨ v.val=h+2)) ∨
  (u=7 ∧ (v.val=h+a.val ∨ v.val=h+b.val)) ∨
    (v=7 ∧ (u.val=h+a.val ∨ u.val=h+b.val))

private instance (h : Nat) (a b : Fin 4) (u v : Fin 8) : Decidable (links h a b u v) := by
  unfold links
  infer_instance

private def table : List (List (Fin 8)) := [
  [0,7,2,1,3,4,5,6],
  [0,7,3,1,2,4,5,6],
  [0,1,7,3,2,4,5,6],
  [0,1,2,3,7,5,4,6],
  [0,1,2,4,5,3,7,6],
  [0,1,2,3,5,4,7,6]
]

private def pick (p : List (Fin 8)) (i : Nat) : Fin 8 := p[i]?.getD 0

private def fits (h : Nat) (a b : Fin 4) (p : List (Fin 8)) : Prop :=
  p.length=8 ∧ p.Nodup ∧ pick p 0=0 ∧ pick p 7=6 ∧
    ∀ i : Fin 7,links h a b (pick p i.val) (pick p (i.val+1))

private instance (h : Nat) (a b : Fin 4) (p : List (Fin 8)) : Decidable (fits h a b p) := by
  unfold fits
  infer_instance

theorem choose (h : Nat) (whereAt : h=0 ∨ h=3) (a b : Fin 4) (gap : a.val+2≤b.val) :
    ∃ f : Fin 8→Fin 8,Function.Injective f ∧ f 0=0 ∧ f 7=6 ∧
      ∀ i : Fin 7,links h a b (f i.castSucc) (f i.succ) := by
  have cover : ∀ i j : Fin 4,i.val+2≤j.val → table.any (fun p=>decide (fits h i j p))=true := by
    rcases whereAt with rfl|rfl <;> decide +kernel
  obtain ⟨p,_,hit⟩ := List.any_eq_true.mp (cover a b gap)
  obtain ⟨sz,unique,first,last,steps⟩ := (of_decide_eq_true hit : fits h a b p)
  let f (i : Fin 8) := pick p i.val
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
end Erdos556External.Odd39SingleFanOrders
