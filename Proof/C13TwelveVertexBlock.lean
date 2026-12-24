module
public meta import Lean.PrivateName
import all C13Block36ExteriorBudget

/-! Christian Hissibini, private. The exterior block has at most one
missing pair. Its clean contacts are read in the actual blue graph. -/
namespace Erdos556External.C13TwelveVertexBlock

open RamseyC9 C13PathBlockDecomposition C13LongChordHole
open Erdos556Splices Erdos556.IndexedPaths
set_option autoImplicit false
set_option maxHeartbeats 0

macro "decompFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `RamseyC9.BlockDecomposition name.getId))

def points {n : Nat} (B : VertexSubset n) : Finset (Fin n) :=
  Finset.univ.map ⟨B.vertex,B.injective⟩

theorem onBlock {n : Nat} (B : VertexSubset n) (i : Fin B.order) : B.vertex i∈points B :=
  Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem fromBlock {n : Nat} (B : VertexSubset n) {x : Fin n} (hx : x∈points B) :
    ∃ i,B.vertex i=x := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
  exact ⟨i,rfl⟩

theorem fresh {n : Nat} (B : VertexSubset n) {x : Fin n} (hx : x∉points B) :
    ∀ i,B.vertex i≠x :=
  fun i eq=>hx (eq ▸ onBlock B i)

theorem pointCount {n : Nat} (B : VertexSubset n) : (points B).card=B.order := by simp [points]

theorem noEarList {n : Nat} {G : Graph n} {B : VertexSubset n}
    (sealed : NoEar G B) {x y : Fin n} (hx : x∈points B) (hy : y∈points B) (ne : x≠y)
    (L : List (Fin n)) (length : 0<L.length) (outside : ∀ z∈L,z∉points B)
    (path : Simple G.Adj (x::(L++[y]))) : False := by
  obtain ⟨i,rfl⟩ := fromBlock B hx
  obtain ⟨j,rfl⟩ := fromBlock B hy
  let labels := B.vertex i::(L++[B.vertex j])
  have count : labels.length=(L.length+1)+1 := by simp [labels,Nat.add_comm]
  let P := ofList labels path count
  have first : P.vertex 0=B.vertex i := rfl
  have last : P.vertex (Fin.last (L.length+1))=B.vertex j := by
    refine ofList_last labels path count (by omega) _ ?_
    simp [labels,List.getLast?_cons]
  let Q : G.SimplePath (L.length+1) (B.vertex i) (B.vertex j) := ⟨P.vertex,P.injective,first,last,P.step⟩
  have within (k : Fin (L.length+1+1)) (more : 0<k.val) (less : k.val<L.length+1) :
      Q.vertex k∈L := by
    have h : k.val-1<L.length := by omega
    have loc : k.val=k.val-1+1 := by omega
    change labels[k.val]∈L
    have val : labels[k.val]=L[k.val-1] := by
      unfold labels
      simp only [List.getElem_cons,show k.val≠0 by omega,List.getElem_append_left h,dite_false]
    rw [val]
    exact List.getElem_mem _
  have equal := sealed Q (by omega) (fun k low high j eq=>
    outside _ (within k low high) (eq ▸ onBlock B j))
  exact ne (congrArg B.vertex equal)

structure Near {n : Nat} (G : Graph n) (C : VertexSubset n) where
  missingA : Fin n
  missingB : Fin n
  all_other : ∀ x∈points C,∀ y∈points C,x≠y → ¬isEdge missingA missingB x y → G.Adj x y

theorem nearlyComplete {n : Nat} (G : Graph n) (C : VertexSubset n) (order : C.order=12)
    (dense : 65≤(G.induced C.vertex).edgeCount) : Nonempty (Near G C) := by
  classical
  let H := G.induced C.vertex
  let missing := (edgePairs C.order).filter (fun e=>¬H.Adj e.1 e.2)
  have total : (edgePairs C.order).length=66 := by rw [order];decide +kernel
  have max : missing.length≤1 := by
    have count := List.length_eq_countP_add_countP
      (l:=edgePairs C.order) (fun e=>decide (H.Adj e.1 e.2))
    have eq : missing.length=(edgePairs C.order).countP (fun e=>decide (¬decide (H.Adj e.1 e.2)=true)) := by
      rw [List.countP_eq_length_filter]
      simp [missing]
    rw [total,←eq] at count
    change 65≤(edgePairs C.order).countP (fun e=>decide (H.Adj e.1 e.2)) at dense
    omega
  have ordered (i j : Fin C.order) (lt : i<j) (no : ¬G.Adj (C.vertex i) (C.vertex j)) :
      (i,j)∈missing := List.mem_filter.mpr
    ⟨(decompFact% RamseyC9.mem_edgePairs_iff).mpr lt,by change decide (¬H.Adj i j)=true;exact decide_eq_true no⟩
  have impossible (a b : Fin n) (i j : Fin C.order)
      (nonhole : ¬isEdge a b (C.vertex i) (C.vertex j)) :
      ¬isEdge a b (C.vertex j) (C.vertex i) := by
    rintro (⟨p,q⟩|⟨p,q⟩)
    · exact nonhole (Or.inr ⟨p,q⟩)
    exact nonhole (Or.inl ⟨p,q⟩)
  have finish (a b : Fin n)
      (claim : ∀ i j,i<j → ¬G.Adj (C.vertex i) (C.vertex j) →
        a=C.vertex i ∧ b=C.vertex j) : Nonempty (Near G C) := by
    refine ⟨⟨a,b,?_⟩⟩
    intro x hx y hy ne noHole
    obtain ⟨i,rfl⟩ := fromBlock C hx
    obtain ⟨j,rfl⟩ := fromBlock C hy
    rcases lt_or_gt_of_ne (fun eq=>ne (congrArg C.vertex eq) : i≠j) with ij|ji
    · by_contra no
      exact noHole (Or.inl (claim i j ij no))
    apply G.symmetric
    by_contra no
    exact impossible a b i j noHole (Or.inl (claim j i ji no))
  cases eq : missing with
  | nil =>
    let zero : Fin C.order := ⟨0,by omega⟩
    apply finish (C.vertex zero) (C.vertex zero)
    intro i j lt no
    have mem := ordered i j lt no
    simp [eq] at mem
  | cons edge tail =>
    have limit : (edge::tail).length≤1 := eq ▸ max
    have empty : tail=[] := List.length_eq_zero_iff.mp (by change tail.length+1≤1 at limit;omega)
    apply finish (C.vertex edge.1) (C.vertex edge.2)
    intro i j lt no
    have mem := ordered i j lt no
    rw [eq,empty] at mem
    have match_ := List.mem_singleton.mp mem
    exact ⟨congrArg (fun e=>C.vertex e.1) match_.symm,congrArg (fun e=>C.vertex e.2) match_.symm⟩

#print axioms noEarList
#print axioms nearlyComplete
end Erdos556External.C13TwelveVertexBlock
