module
import all Odd29BlockPartition

namespace Erdos556External.C36Q3WindowData
open Odd29ContactRoutes Odd29ContactBlocks
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

def graph0 : Roads 4 where
  rows := id
  edges := [(0, 1), (1, 2), (2, 3), (0, 2), (0, 3)]
  mask := fun a b=>([[2, 30, 14, 30], [30, 2, 30, 28], [14, 30, 2, 30], [30, 28, 30, 2]][a.val]?.getD [])[b.val]?.getD 0
  routes a b d :=
    match a.val,b.val,d with
    | 0,0,1 => [0]
    | 0,1,1 => [0, 1]
    | 0,1,2 => [0, 1]
    | 0,1,3 => [0, 2, 1]
    | 0,1,4 => [0, 3, 2, 1]
    | 0,2,1 => [0, 2]
    | 0,2,2 => [0, 2]
    | 0,2,3 => [0, 1, 2]
    | 0,3,1 => [0, 3]
    | 0,3,2 => [0, 3]
    | 0,3,3 => [0, 2, 3]
    | 0,3,4 => [0, 1, 2, 3]
    | 1,0,1 => [1, 0]
    | 1,0,2 => [1, 0]
    | 1,0,3 => [1, 2, 0]
    | 1,0,4 => [1, 2, 3, 0]
    | 1,1,1 => [1]
    | 1,2,1 => [1, 2]
    | 1,2,2 => [1, 2]
    | 1,2,3 => [1, 0, 2]
    | 1,2,4 => [1, 0, 3, 2]
    | 1,3,2 => [1, 0, 3]
    | 1,3,3 => [1, 0, 3]
    | 1,3,4 => [1, 0, 2, 3]
    | 2,0,1 => [2, 0]
    | 2,0,2 => [2, 0]
    | 2,0,3 => [2, 1, 0]
    | 2,1,1 => [2, 1]
    | 2,1,2 => [2, 1]
    | 2,1,3 => [2, 0, 1]
    | 2,1,4 => [2, 3, 0, 1]
    | 2,2,1 => [2]
    | 2,3,1 => [2, 3]
    | 2,3,2 => [2, 3]
    | 2,3,3 => [2, 0, 3]
    | 2,3,4 => [2, 1, 0, 3]
    | 3,0,1 => [3, 0]
    | 3,0,2 => [3, 0]
    | 3,0,3 => [3, 2, 0]
    | 3,0,4 => [3, 2, 1, 0]
    | 3,1,2 => [3, 0, 1]
    | 3,1,3 => [3, 0, 1]
    | 3,1,4 => [3, 0, 2, 1]
    | 3,2,1 => [3, 2]
    | 3,2,2 => [3, 2]
    | 3,2,3 => [3, 0, 2]
    | 3,2,4 => [3, 0, 1, 2]
    | 3,3,1 => [3]
    | _,_,_ => []

def graph1 : Roads 4 where
  rows := id
  edges := [(0, 1), (1, 2), (2, 3), (0, 2), (1, 3)]
  mask := fun a b=>([[2, 30, 30, 28], [30, 2, 14, 30], [30, 14, 2, 30], [28, 30, 30, 2]][a.val]?.getD [])[b.val]?.getD 0
  routes a b d :=
    match a.val,b.val,d with
    | 0,0,1 => [0]
    | 0,1,1 => [0, 1]
    | 0,1,2 => [0, 1]
    | 0,1,3 => [0, 2, 1]
    | 0,1,4 => [0, 2, 3, 1]
    | 0,2,1 => [0, 2]
    | 0,2,2 => [0, 2]
    | 0,2,3 => [0, 1, 2]
    | 0,2,4 => [0, 1, 3, 2]
    | 0,3,2 => [0, 1, 3]
    | 0,3,3 => [0, 1, 3]
    | 0,3,4 => [0, 1, 2, 3]
    | 1,0,1 => [1, 0]
    | 1,0,2 => [1, 0]
    | 1,0,3 => [1, 2, 0]
    | 1,0,4 => [1, 3, 2, 0]
    | 1,1,1 => [1]
    | 1,2,1 => [1, 2]
    | 1,2,2 => [1, 2]
    | 1,2,3 => [1, 0, 2]
    | 1,3,1 => [1, 3]
    | 1,3,2 => [1, 3]
    | 1,3,3 => [1, 2, 3]
    | 1,3,4 => [1, 0, 2, 3]
    | 2,0,1 => [2, 0]
    | 2,0,2 => [2, 0]
    | 2,0,3 => [2, 1, 0]
    | 2,0,4 => [2, 3, 1, 0]
    | 2,1,1 => [2, 1]
    | 2,1,2 => [2, 1]
    | 2,1,3 => [2, 0, 1]
    | 2,2,1 => [2]
    | 2,3,1 => [2, 3]
    | 2,3,2 => [2, 3]
    | 2,3,3 => [2, 1, 3]
    | 2,3,4 => [2, 0, 1, 3]
    | 3,0,2 => [3, 1, 0]
    | 3,0,3 => [3, 1, 0]
    | 3,0,4 => [3, 1, 2, 0]
    | 3,1,1 => [3, 1]
    | 3,1,2 => [3, 1]
    | 3,1,3 => [3, 2, 1]
    | 3,1,4 => [3, 2, 0, 1]
    | 3,2,1 => [3, 2]
    | 3,2,2 => [3, 2]
    | 3,2,3 => [3, 1, 2]
    | 3,2,4 => [3, 1, 0, 2]
    | 3,3,1 => [3]
    | _,_,_ => []

def graph2 : Roads 4 where
  rows := id
  edges := [(0, 1), (1, 2), (2, 3), (0, 3), (1, 3)]
  mask := fun a b=>([[2, 30, 28, 30], [30, 2, 30, 14], [28, 30, 2, 30], [30, 14, 30, 2]][a.val]?.getD [])[b.val]?.getD 0
  routes a b d :=
    match a.val,b.val,d with
    | 0,0,1 => [0]
    | 0,1,1 => [0, 1]
    | 0,1,2 => [0, 1]
    | 0,1,3 => [0, 3, 1]
    | 0,1,4 => [0, 3, 2, 1]
    | 0,2,2 => [0, 1, 2]
    | 0,2,3 => [0, 1, 2]
    | 0,2,4 => [0, 1, 3, 2]
    | 0,3,1 => [0, 3]
    | 0,3,2 => [0, 3]
    | 0,3,3 => [0, 1, 3]
    | 0,3,4 => [0, 1, 2, 3]
    | 1,0,1 => [1, 0]
    | 1,0,2 => [1, 0]
    | 1,0,3 => [1, 3, 0]
    | 1,0,4 => [1, 2, 3, 0]
    | 1,1,1 => [1]
    | 1,2,1 => [1, 2]
    | 1,2,2 => [1, 2]
    | 1,2,3 => [1, 3, 2]
    | 1,2,4 => [1, 0, 3, 2]
    | 1,3,1 => [1, 3]
    | 1,3,2 => [1, 3]
    | 1,3,3 => [1, 0, 3]
    | 2,0,2 => [2, 1, 0]
    | 2,0,3 => [2, 1, 0]
    | 2,0,4 => [2, 1, 3, 0]
    | 2,1,1 => [2, 1]
    | 2,1,2 => [2, 1]
    | 2,1,3 => [2, 3, 1]
    | 2,1,4 => [2, 3, 0, 1]
    | 2,2,1 => [2]
    | 2,3,1 => [2, 3]
    | 2,3,2 => [2, 3]
    | 2,3,3 => [2, 1, 3]
    | 2,3,4 => [2, 1, 0, 3]
    | 3,0,1 => [3, 0]
    | 3,0,2 => [3, 0]
    | 3,0,3 => [3, 1, 0]
    | 3,0,4 => [3, 2, 1, 0]
    | 3,1,1 => [3, 1]
    | 3,1,2 => [3, 1]
    | 3,1,3 => [3, 0, 1]
    | 3,2,1 => [3, 2]
    | 3,2,2 => [3, 2]
    | 3,2,3 => [3, 1, 2]
    | 3,2,4 => [3, 0, 1, 2]
    | 3,3,1 => [3]
    | _,_,_ => []

def graph3 : Roads 4 where
  rows := id
  edges := [(0, 1), (1, 2), (2, 3), (0, 2), (0, 3), (1, 3)]
  mask := fun a b=>([[2, 30, 30, 30], [30, 2, 30, 30], [30, 30, 2, 30], [30, 30, 30, 2]][a.val]?.getD [])[b.val]?.getD 0
  routes a b d :=
    match a.val,b.val,d with
    | 0,0,1 => [0]
    | 0,1,1 => [0, 1]
    | 0,1,2 => [0, 1]
    | 0,1,3 => [0, 2, 1]
    | 0,1,4 => [0, 2, 3, 1]
    | 0,2,1 => [0, 2]
    | 0,2,2 => [0, 2]
    | 0,2,3 => [0, 1, 2]
    | 0,2,4 => [0, 1, 3, 2]
    | 0,3,1 => [0, 3]
    | 0,3,2 => [0, 3]
    | 0,3,3 => [0, 1, 3]
    | 0,3,4 => [0, 1, 2, 3]
    | 1,0,1 => [1, 0]
    | 1,0,2 => [1, 0]
    | 1,0,3 => [1, 2, 0]
    | 1,0,4 => [1, 2, 3, 0]
    | 1,1,1 => [1]
    | 1,2,1 => [1, 2]
    | 1,2,2 => [1, 2]
    | 1,2,3 => [1, 0, 2]
    | 1,2,4 => [1, 0, 3, 2]
    | 1,3,1 => [1, 3]
    | 1,3,2 => [1, 3]
    | 1,3,3 => [1, 0, 3]
    | 1,3,4 => [1, 0, 2, 3]
    | 2,0,1 => [2, 0]
    | 2,0,2 => [2, 0]
    | 2,0,3 => [2, 1, 0]
    | 2,0,4 => [2, 1, 3, 0]
    | 2,1,1 => [2, 1]
    | 2,1,2 => [2, 1]
    | 2,1,3 => [2, 0, 1]
    | 2,1,4 => [2, 0, 3, 1]
    | 2,2,1 => [2]
    | 2,3,1 => [2, 3]
    | 2,3,2 => [2, 3]
    | 2,3,3 => [2, 0, 3]
    | 2,3,4 => [2, 0, 1, 3]
    | 3,0,1 => [3, 0]
    | 3,0,2 => [3, 0]
    | 3,0,3 => [3, 1, 0]
    | 3,0,4 => [3, 1, 2, 0]
    | 3,1,1 => [3, 1]
    | 3,1,2 => [3, 1]
    | 3,1,3 => [3, 0, 1]
    | 3,1,4 => [3, 0, 2, 1]
    | 3,2,1 => [3, 2]
    | 3,2,2 => [3, 2]
    | 3,2,3 => [3, 0, 2]
    | 3,2,4 => [3, 0, 1, 2]
    | 3,3,1 => [3]
    | _,_,_ => []

def roads (k : Fin 4) : Roads 4 := [graph0,graph1,graph2,graph3][k.val]

theorem valid (k : Fin 4) : (roads k).Valid 5 := by fin_cases k <;> decide +kernel

theorem cap (k : Fin 4) : canChoose (roads k).conflict 5 (labels 5)=false := by
  fin_cases k <;> decide +kernel

def select {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, a::rest => select (k+1) rest ++ (select k rest).map (List.cons a)

theorem select_of_sublist {α : Type} (D L : List α) (sub : D.Sublist L) : D∈select D.length L := by
  induction sub with
  | slnil => simp [select]
  | @cons d l a sub ih =>
    cases d with
    | nil => change ([] : List α)∈[[]];simp
    | cons x xs =>
      change (x::xs)∈select (xs.length+1) (a::l)
      rw [select]
      exact List.mem_append.mpr (Or.inl ih)
  | @cons_cons d l a sub ih =>
    change (a::d)∈select (d.length+1) (a::l)
    rw [select]
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))

def footprintClass (k : Fin 4) (D : List (Label 5)) : Prop :=
  (∃ c : Fin 5,∀ r : Fin 4,(r,c)∈D) ∨
    (k≠3 ∧ ∃ a b : Fin 4,a≠b ∧ (a,0)∈D ∧ (b,0)∈D ∧ (a,4)∈D ∧ (b,4)∈D)

def classBool (k : Fin 4) (D : List (Label 5)) : Bool :=
  (List.finRange 5).any (fun c=>(List.finRange 4).all (fun r=>decide ((r,c)∈D))) ||
  (decide (k≠3) && (List.finRange 4).any fun a=>(List.finRange 4).any fun b=>
    decide (a≠b ∧ (a,0)∈D ∧ (b,0)∈D ∧ (a,4)∈D ∧ (b,4)∈D))

theorem class_of_bool {k : Fin 4} {D : List (Label 5)} (h : classBool k D=true) : footprintClass k D := by
  rcases Bool.or_eq_true_iff.mp h with full|ends
  · obtain ⟨c,_,each⟩ := List.any_eq_true.mp full
    exact Or.inl ⟨c,fun r=>of_decide_eq_true (List.all_eq_true.mp each r (List.mem_finRange r))⟩
  obtain ⟨notClique,choices⟩ := Bool.and_eq_true_iff.mp ends
  obtain ⟨a,_,rest⟩ := List.any_eq_true.mp choices
  obtain ⟨b,_,known⟩ := List.any_eq_true.mp rest
  exact Or.inr ⟨of_decide_eq_true notClique,a,b,of_decide_eq_true known⟩

theorem classification (k : Fin 4) :
    ((select 4 (labels 5)).all (fun D=>decide
      (D.Pairwise (fun a b=>near (roads k).conflict a b=true) → classBool k D=true)))=true := by
  fin_cases k <;> decide +kernel

#print axioms classification
end Erdos556External.C36Q3WindowData
