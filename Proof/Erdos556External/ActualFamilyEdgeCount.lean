module
import all Erdos556External.ActualCoreComponents
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Christian Hissibini, private. Count the same edges in the induced
subtype and in the distinct family enumerating its vertices. -/
namespace Erdos556External.ActualFamilyEdgeCount

open RamseyC9 SimpleGraph
open scoped Classical BigOperators
set_option autoImplicit false

theorem eq_edgeCountIn {N : Nat} (G : Graph N) (xs : List (Fin N))
    (distinct : xs.Nodup) :
    ((InitialCoreConnectivity.actualGraph G).induce {v | v∈xs}).edgeFinset.card=G.edgeCountIn xs := by
  classical
  let V := {v : Fin N // v∈xs}
  let H : SimpleGraph V := (InitialCoreConnectivity.actualGraph G).induce {v | v∈xs}
  let label : Fin xs.length → V := fun i => ⟨xs[i.val],List.getElem_mem i.isLt⟩
  have injective : Function.Injective label := by
    intro i j same
    exact Fin.ext (distinct.eq_of_getElem_eq i.isLt j.isLt (congrArg Subtype.val same))
  have onto : Function.Surjective label := by
    intro v
    obtain ⟨i,inside,same⟩ := List.mem_iff_getElem.1 v.property
    exact ⟨⟨i,inside⟩,Subtype.ext same⟩
  let labels := Equiv.ofBijective label ⟨injective,onto⟩
  have row (v : V) : H.degree v = G.degreeIn xs v.val := by
    rw [←card_neighborSet_eq_degree]
    have agree : Fintype.card (H.neighborSet v) =
        TwoPathExtension.degree ((InitialCoreConnectivity.actualGraph G).induce {w | w∈xs}).Adj v :=
      Fintype.card_congr (Equiv.refl _)
    exact agree.trans (ActualCoreComponents.family_degree G xs distinct v)
  have listed : (List.finRange xs.length).map (fun i=>(label i).val)=xs := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_finRange,label,Fin.val_cast]
  have total : (∑ v : V,H.degree v)=(xs.map (G.degreeIn xs)).sum := by
    calc
      _ = ∑ i : Fin xs.length,H.degree (labels i) := (Fintype.sum_equiv labels _ _ (fun _=>rfl)).symm
      _ = ∑ i : Fin xs.length,G.degreeIn xs (label i).val := Finset.sum_congr rfl (fun i _=>row (labels i))
      _ = ((List.finRange xs.length).map fun i=>G.degreeIn xs (label i).val).sum := by
        rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
      _ = _ := by
        change (((List.finRange xs.length).map ((G.degreeIn xs) ∘ fun i => (label i).val))).sum=_
        rw [←List.map_map,listed]
  rw [H.sum_degrees_eq_twice_card_edges] at total
  have counted := G.degree_sum xs
  change (xs.map (G.degreeIn xs)).sum=2*G.edgeCountIn xs at counted
  have actual : H.edgeFinset.card=G.edgeCountIn xs := by omega
  calc
    _ = Nat.card ((InitialCoreConnectivity.actualGraph G).induce {w | w∈xs}).edgeSet := by
      rw [Nat.card_eq_fintype_card,card_edgeSet]
    _ = Nat.card H.edgeSet := rfl
    _ = H.edgeFinset.card := by rw [Nat.card_eq_fintype_card,card_edgeSet]
    _ = _ := actual

#print axioms eq_edgeCountIn

end Erdos556External.ActualFamilyEdgeCount
