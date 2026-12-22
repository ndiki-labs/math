module
import all Erdos556.OddReturn

/-! Private #556, Christian Hissibini.
Simple routes with prescribed endpoints, an exact EDGE count, and actual
vertex support. Used for r85 IMPAIRS-TRANSPORT-STABLES.md: attach one or two
new endpoints while keeping the old route and its interior unchanged.
-/
namespace Erdos556External.LayerRoutes

open Erdos556 OddWindows
universe u

structure Route {V : Type u} (edge : V → V → Prop) (pool : List V)
    (length : Nat) (first last : V) where
  path : Path edge (length+1)
  starts : path.vertex ⟨0,by omega⟩=first
  ends : path.vertex ⟨length,by omega⟩=last
  inside : ∀ i,path.vertex i ∈ pool

def Route.widen {V : Type u} {edge : V → V → Prop} {pool larger : List V}
    {length : Nat} {first last : V} (route : Route edge pool length first last)
    (subset : pool ⊆ larger) : Route edge larger length first last :=
  ⟨route.path,route.starts,route.ends,fun i => subset (route.inside i)⟩

def prependVertex {V : Type u} {q : Nat} (x : V) (old : Fin q → V)
    (i : Fin (q+1)) : V :=
  if zero : i.val=0 then x else old ⟨i.val-1,by omega⟩

def Route.prepend {V : Type u} {edge : V → V → Prop} {pool : List V}
    {length : Nat} {first last : V} (route : Route edge pool length first last)
    (x : V) (fresh : x ∉ pool) (attachment : edge x first) :
    Route edge (x::pool) (length+1) x last where
  path := {
    vertex := prependVertex x route.path.vertex
    injective := by
      intro i j same
      unfold prependVertex at same
      split at same <;> split at same
      · exact Fin.ext (by omega)
      · exact False.elim (fresh (same ▸ route.inside _))
      · exact False.elim (fresh (same.symm ▸ route.inside _))
      · have equal : i.val-1=j.val-1 :=
          congrArg (fun k : Fin (length+1) => k.val) (route.path.injective same)
        exact Fin.ext (by omega)
    step := by
      intro i
      by_cases zero : i.val=0
      · have atFirst : edge x (route.path.vertex ⟨0,by omega⟩) := by
          rw [route.starts]
          exact attachment
        simpa [prependVertex,zero] using atFirst
      · have oldStep := route.path.step ⟨i.val-1,by omega⟩
        have next : i.val+1-1=(i.val-1)+1 := by omega
        simpa [prependVertex,zero,show i.val+1 ≠ 0 by omega,next] using oldStep }
  starts := by simp [prependVertex]
  ends := by simpa [prependVertex] using route.ends
  inside := by
    intro i
    change prependVertex x route.path.vertex i ∈ x::pool
    unfold prependVertex
    split
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (route.inside _)

def appendVertex {V : Type u} {q : Nat} (old : Fin q → V) (y : V)
    (i : Fin (q+1)) : V :=
  if before : i.val<q then old ⟨i.val,before⟩ else y

def Route.append {V : Type u} {edge : V → V → Prop} {pool : List V}
    {length : Nat} {first last : V} (route : Route edge pool length first last)
    (y : V) (fresh : y ∉ pool) (attachment : edge last y) :
    Route edge (y::pool) (length+1) first y where
  path := {
    vertex := appendVertex route.path.vertex y
    injective := by
      intro i j same
      unfold appendVertex at same
      split at same <;> split at same
      · exact Fin.ext (congrArg (fun k : Fin (length+1) => k.val) (route.path.injective same))
      · exact False.elim (fresh (same ▸ route.inside _))
      · exact False.elim (fresh (same.symm ▸ route.inside _))
      · exact Fin.ext (by omega)
    step := by
      intro i
      have before : i.val<length+1 := by omega
      by_cases next : i.val+1<length+1
      · simpa [appendVertex,before,next] using route.path.step ⟨i.val,by omega⟩
      · have lastIndex : i.val=length := by omega
        simpa [appendVertex,before,next,lastIndex,route.ends] using attachment }
  starts := by simpa [appendVertex] using route.starts
  ends := by simp [appendVertex]
  inside := by
    intro i
    change appendVertex route.path.vertex y i ∈ y::pool
    unfold appendVertex
    split
    · exact List.mem_cons_of_mem y (route.inside _)
    · exact List.mem_cons_self

theorem attach_start {V : Type u} {edge : V → V → Prop} {pool : List V}
    {length : Nat} {first last : V} (route : Route edge pool length first last)
    (x : V) (fresh : x ∉ pool) (attachment : edge x first) :
    Nonempty (Route edge (x::pool) (length+1) x last) :=
  ⟨route.prepend x fresh attachment⟩

theorem attach_finish {V : Type u} {edge : V → V → Prop} {pool : List V}
    {length : Nat} {first last : V} (route : Route edge pool length first last)
    (y : V) (fresh : y ∉ pool) (attachment : edge last y) :
    Nonempty (Route edge (y::pool) (length+1) first y) :=
  ⟨route.append y fresh attachment⟩

theorem attach_two_ends {V : Type u} {edge : V → V → Prop} {pool : List V}
    {length : Nat} {first last : V} (route : Route edge pool length first last)
    (x y : V) (xFresh : x ∉ pool) (yFresh : y ∉ pool) (different : x ≠ y)
    (enter : edge x first) (exit : edge last y) :
    Nonempty (Route edge (x::y::pool) (length+2) x y) := by
  have remaining : y ∉ x::pool := by
    intro member
    rcases List.mem_cons.mp member with same | old
    · exact different same.symm
    · exact yFresh old
  have joined := (route.prepend x xFresh enter).append y remaining exit
  have subset : y::x::pool ⊆ x::y::pool := by
    intro v hv
    simp only [List.mem_cons] at hv ⊢
    rcases hv with rfl | rfl | old
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr old)
  exact ⟨joined.widen subset⟩

#check attach_start
#print axioms attach_start
#check attach_finish
#print axioms attach_finish
#check attach_two_ends
#print axioms attach_two_ends

end Erdos556External.LayerRoutes
