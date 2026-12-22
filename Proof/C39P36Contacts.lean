module
import all C39P36ContactTable
import all Erdos556External.TwoPathExtension
import Mathlib.Combinatorics.SimpleGraph.Basic

namespace Erdos556External.C39P36Contacts
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped BigOperators Classical
set_option autoImplicit false
universe u

theorem locked {V : Type u} (G : SimpleGraph V) (P : Path G.Adj (36+1))
    (x y z : V) (different : x≠y)
    (outsideX : ∀ i,P.vertex i≠x) (outsideY : ∀ i,P.vertex i≠y)
    (outsideZ : ∀ i,P.vertex i≠z) (xz : G.Adj x z) (zy : G.Adj z y)
    (absent : ¬Extends P) (dense : 20≤contacts P x+contacts P y) :
    (∀ i : Fin 37,G.Adj x (P.vertex i) ↔ i.val%4=0) ∧
    (∀ i : Fin 37,G.Adj y (P.vertex i) ↔ i.val%4=0) := by
  classical
  let active (v : V) (i : Nat) : Bool :=
    if below : i<37 then decide (G.Adj v (P.vertex ⟨i,below⟩)) else false
  have read (v : V) {i : Nat} (below : i<37) :
      active v i=true ↔ G.Adj v (P.vertex ⟨i,below⟩) := by
    simp only [active,dite_eq_left below,decide_eq_true_eq]
  let symm : ∀ a b : V,G.Adj a b → G.Adj b a := fun _ _ e=>e.symm
  let loopless : ∀ v : V,¬G.Adj v v := fun _=>G.irrefl
  have noNext (v : V) (outside : ∀ i,P.vertex i≠v) (i : Nat) (room : i+1<37) :
      ¬(active v i=true ∧ active v (i+1)=true) := by
    rintro ⟨head,tail⟩
    exact absent (CommonNeighborExtension.consecutive symm P v outside ⟨i,by omega⟩ ⟨i+1,room⟩
      rfl ((read v (by omega)).mp head) ((read v room).mp tail))
  have noCross (u v : V) (distinct : u≠v) (outsideU : ∀ i,P.vertex i≠u)
      (outsideV : ∀ i,P.vertex i≠v) (entry : G.Adj u z) (tailLink : G.Adj z v)
      (i j : Nat) (lower : i + 2 ≤ j) (upper : j ≤ i + 3) (room : j<37) :
      ¬(active u i=true ∧ active v j=true) := by
    rintro ⟨head,tail⟩
    exact absent (CommonNeighborExtension.via_common symm loopless P u v z distinct outsideU outsideV
      outsideZ entry tailLink ⟨i,by omega⟩ ⟨j,room⟩ lower upper
      ((read u (by omega)).mp head) ((read v room).mp tail))
  have oneDirection (u v : V) (distinct : u≠v) (outsideU : ∀ i,P.vertex i≠u)
      (outsideV : ∀ i,P.vertex i≠v) (i j : Nat) (order : i<j) (room : j+1<37) :
      ¬(active u i=true ∧ active v (i+1)=true ∧ active u j=true ∧ active v (j+1)=true) := by
    rintro ⟨uFirst,vFirst,uLater,vLater⟩
    by_cases separated : i+1<j
    · let I : Fin 37 := ⟨i,by omega⟩
      let J : Fin 37 := ⟨j,by omega⟩
      have endRoom : J.val<36 := by dsimp [J];omega
      exact absent (CommonNeighborExtension.rotate_pairs (p:=36)
        symm P u v distinct outsideU outsideV I J separated endRoom
        ((read u (i:=i) (by omega)).mp uFirst) ((read u (i:=j) (by omega)).mp uLater)
        ((read v (i:=i+1) (by omega)).mp vFirst) ((read v (i:=j+1) room).mp vLater))
    have adjacent : i+1=j := by omega
    exact noNext u outsideU i (by omega) ⟨uFirst,by rwa [adjacent]⟩
  have sum (v : V) : (∑ i ∈ Finset.range 37,if active v i then 1 else 0)=contacts P v := by
    have count : contacts P v=(Finset.univ.filter (fun i : Fin 37=>G.Adj v (P.vertex i))).card := by
      unfold contacts
      exact Fintype.card_of_subtype (Finset.univ.filter (fun i : Fin 37=>G.Adj v (P.vertex i)))
        (by intro i;simp)
    rw [count,Finset.card_filter,←Fin.sum_univ_eq_sum_range (fun i=>if active v i then 1 else 0) 37]
    apply Finset.sum_congr rfl
    intro i _
    simp only [read v i.isLt]
  have paid : 20≤∑ i ∈ Finset.range 37,((if active x i then 1 else 0)+(if active y i then 1 else 0)) := by
    rw [Finset.sum_add_distrib,sum,sum]
    exact dense
  have full := C39P36ContactTable.locked (active x) (active y)
    (fun i room=>⟨noNext x outsideX i room,noNext y outsideY i room⟩)
    (fun i j lo hi room=>⟨noCross x y different outsideX outsideY xz zy i j lo hi room,
      noCross y x different.symm outsideY outsideX zy.symm xz.symm i j lo hi room⟩)
    (fun i j order room=>⟨oneDirection x y different outsideX outsideY i j order room,
      oneDirection y x different.symm outsideY outsideX i j order room⟩) paid
  constructor
  · intro i
    rw [←read x i.isLt,(full i.val i.isLt).1,decide_eq_true_eq]
  intro i
  rw [←read y i.isLt,(full i.val i.isLt).2,decide_eq_true_eq]

/-- Any neighbor of a saturated contact profile stays on the same support. -/
theorem locked_neighbor {V : Type u} (G : SimpleGraph V) (P : Path G.Adj (36+1))
    (x w : V) (outsideX : ∀ i,P.vertex i≠x) (outsideW : ∀ i,P.vertex i≠w)
    (adjacent : G.Adj x w) (absent : ¬Extends P)
    (profile : ∀ i : Fin 37,G.Adj x (P.vertex i) ↔ i.val%4=0) :
    ∀ j : Fin 37,G.Adj w (P.vertex j) → j.val%4=0 := by
  intro j contactsJ
  by_contra remainder
  let symm : ∀ a b : V,G.Adj a b → G.Adj b a := fun _ _ e=>e.symm
  let loopless : ∀ v : V,¬G.Adj v v := fun _=>G.irrefl
  have room := j.isLt
  by_cases near : j.val%4≤2
  · let i : Fin 37 := ⟨j.val-j.val%4,by omega⟩
    have divisible : i.val%4=0 := by dsimp [i];omega
    exact absent (two_fresh_link symm loopless P x w outsideX outsideW adjacent i j
      (by dsimp [i];omega) (by dsimp [i];omega) ((profile i).mpr divisible) contactsJ)
  let i : Fin 37 := ⟨j.val+1,by omega⟩
  have divisible : i.val%4=0 := by dsimp [i];omega
  exact absent (two_fresh_link symm loopless P w x outsideW outsideX adjacent.symm j i
    (by dsimp [i];omega) (by dsimp [i];omega) contactsJ ((profile i).mpr divisible))

#print axioms locked
#print axioms locked_neighbor
end Erdos556External.C39P36Contacts
