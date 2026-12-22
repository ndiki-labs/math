module
import all Erdos556External.SparseWeakAllocation
import all Erdos556.IndexedPaths
import all Erdos556.CommonNeighbourPools
import all Erdos556.OddReturn

/-! Private #556, Christian Hissibini.
Consumer for the rare-bridge concentration argument: an injective order
of m witnesses, one or two indexed bridge slots, real common-neighbour
lists and the two parity marks construct the exact simple odd cycle.
The bridge order and its source recruitment remain separate obligations.
-/
namespace Erdos556External.SparseOrderedCycle

open Erdos556 CommonNeighbourPools

theorem cycle_from_sparse_order {N m t : Nat} (positive : 0 < m)
    (vertices : List (Fin N)) (distinct : vertices.Nodup)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (order : Fin m → Fin N) (orderDistinct : Function.Injective order)
    (outside : ∀ i,∀ x ∈ vertices,order i ≠ x)
    (indices : Fin t → Fin (m-1)) (indexDistinct : Function.Injective indices)
    (weakEnough : ∀ j,t+2 ≤ (common vertices colour c
      (order ⟨(indices j).val,by omega⟩) (order ⟨(indices j).val+1,by omega⟩)).length)
    (strongEnough : ∀ i : Fin (m-1),(∀ j,indices j ≠ i) → m+1 ≤ (common vertices colour c
      (order ⟨i.val,by omega⟩) (order ⟨i.val+1,by omega⟩)).length)
    (a b : Fin N) (aIn : a ∈ vertices) (bIn : b ∈ vertices) (different : a ≠ b)
    (edge : colour a b=c) (exit : colour b (order ⟨0,positive⟩)=c)
    (enter : colour (order ⟨m-1,by omega⟩) a=c) :
    MonochromaticCycle (2*m+1) colour := by
  let choices := fun i : Fin (m-1) => common vertices colour c
    (order ⟨i.val,by omega⟩) (order ⟨i.val+1,by omega⟩)
  obtain ⟨anchors,anchorsDistinct,selected⟩ := SparseWeakAllocation.select_sparse indices indexDistinct
    choices [a,b] (fun _ => common_distinct _ _ _ _ _ distinct)
    (by intro j; simpa using weakEnough j)
    (by intro i hi; have size := strongEnough i hi
        change m-1+[a,b].length ≤ (choices i).length
        simp only [List.length_cons,List.length_nil]
        change m+1 ≤ (choices i).length at size
        omega)
  let chain : OddReturn.ReservedChain (fun x y => colour x y=c) m := {
    witness := order
    anchor := anchors
    witnessesDistinct := orderDistinct
    anchorsDistinct := anchorsDistinct
    disjoint := fun i j => outside i _ ((mem_common _ _ _ _ _ _).mp (selected j).1).1
    enter := fun i => (common_transition _ _ symmetric _ _ _ _ (selected i).1).1
    leave := fun i => (common_transition _ _ symmetric _ _ _ _ (selected i).1).2 }
  let inside : OddWindows.Path (fun x y => colour x y=c) 2 :=
    IndexedPaths.ofList [a,b] ⟨by simp [different],.cons edge (.single b)⟩ rfl
  have witnessFresh : ∀ i j,inside.vertex i ≠ chain.witness j := by
    intro i j
    have hi := i.isLt
    have cases : i.val=0 ∨ i.val=1 := by omega
    rcases cases with zero | one
    · have equal : i=(⟨0,by decide⟩ : Fin 2) := Fin.ext zero
      subst i
      exact (outside j a aIn).symm
    · have equal : i=(⟨1,by decide⟩ : Fin 2) := Fin.ext one
      subst i
      exact (outside j b bIn).symm
  have anchorFresh : ∀ i j,inside.vertex i ≠ chain.anchor j := by
    intro i j
    have hi := i.isLt
    have cases : i.val=0 ∨ i.val=1 := by omega
    rcases cases with zero | one
    · have equal : i=(⟨0,by decide⟩ : Fin 2) := Fin.ext zero
      subst i
      intro same
      change a=anchors j at same
      exact (selected j).2 (by simp [← same])
    · have equal : i=(⟨1,by decide⟩ : Fin 2) := Fin.ext one
      subst i
      intro same
      change b=anchors j at same
      exact (selected j).2 (by simp [← same])
  let back : OddReturn.ReturnFor colour c inside order := {
    chain := chain
    witnessesInFamily := fun i => ⟨i,rfl⟩
    positiveWitnesses := positive
    positivePath := by decide
    witnessFresh := witnessFresh
    anchorFresh := anchorFresh
    exit := exit
    enter := enter }
  exact back.closeOdd (D := 1) (by omega)

#check cycle_from_sparse_order
#print axioms cycle_from_sparse_order

end Erdos556External.SparseOrderedCycle
