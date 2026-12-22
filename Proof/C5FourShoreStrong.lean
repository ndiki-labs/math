module
import all C5FourDenseShore

/-! A nonedge in a near-complete four-vertex shore with five or more
edges is joined by an internal path of three edges. -/
namespace Erdos556External.C5FourShoreStrong

open RamseyC12 C12ShortCircumference C5NeighbourhoodEdges C5ExteriorSideCounts
open scoped BigOperators
set_option autoImplicit false

theorem contact_adjacent {n : Nat} (G : Graph n) (Z : Finset (Fin n))
    (four : Z.card=4) (nearly : C5FourDenseShore.AtMostOneMissing G Z)
    (edgeFloor : 5≤G.edgeCountIn Z.toList) (avoid : ¬G.ContainsCycle 5)
    {x a b : Fin n} (outside : x∉Z) (aZ : a∈Z) (bZ : b∈Z) (ab : a≠b)
    (xa : (relation G).Adj x a) (xb : (relation G).Adj x b) : (relation G).Adj a b := by
  classical
  let H := relation G
  by_contra absent
  let A : Finset (Fin n) := {a,b}
  let R := Z\A
  have aSize : A.card=2 := by simp [A,ab]
  have aIn : A⊆Z := by simp [A,Finset.insert_subset_iff,aZ,bZ]
  have rSize : R.card=2 := by
    have bill := Finset.card_sdiff_add_card_eq_card aIn
    change R.card+A.card=Z.card at bill
    omega
  obtain ⟨c,hc,d,hd,cd⟩ := Finset.one_lt_card.mp (by omega : 1<R.card)
  have cZ := (Finset.mem_sdiff.mp hc).1
  have dZ := (Finset.mem_sdiff.mp hd).1
  have ca : c≠a := fun eq=>(Finset.mem_sdiff.mp hc).2 (eq.symm ▸ (by simp [A] : a∈A))
  have cb : c≠b := fun eq=>(Finset.mem_sdiff.mp hc).2 (eq.symm ▸ (by simp [A] : b∈A))
  have da : d≠a := fun eq=>(Finset.mem_sdiff.mp hd).2 (eq.symm ▸ (by simp [A] : a∈A))
  have db : d≠b := fun eq=>(Finset.mem_sdiff.mp hd).2 (eq.symm ▸ (by simp [A] : b∈A))
  have empty_pair {p q : Fin n} (none : ¬H.Adj p q) :
      G.edgeCountIn ({p,q}:Finset (Fin n)).toList=0 := by
    apply no_edges
    intro y hy z hz
    apply Bool.eq_false_of_not_eq_true
    intro edge
    have hy' := Finset.mem_toList.mp hy
    have hz' := Finset.mem_toList.mp hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy' hz'
    rcases hy' with rfl|rfl <;> rcases hz' with rfl|rfl
    · exact H.loopless _ edge
    · exact none edge
    · exact none (H.symmetric edge)
    exact H.loopless _ edge
  have cdEdge : H.Adj c d := by
    by_contra cdAbsent
    have rEq : ({c,d}:Finset (Fin n))=R := Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff,hc,hd]) (by simp [cd,rSize])
    have cutCap : G.cutCount A.toList R.toList≤4 := by
      rw [cut_sum]
      have term (x : Fin n) (_ : x∈A) : G.degreeIn R.toList x≤2 := by
        rw [degree_card,←rSize]
        exact Finset.card_le_card (Finset.filter_subset _ _)
      calc
        _ ≤ A.card • 2 := Finset.sum_le_card_nsmul _ _ _ term
        _ = 4 := by rw [aSize]; decide
    have ledger := edge_split G A R Finset.disjoint_sdiff
    have eA : G.edgeCountIn A.toList=0 := empty_pair absent
    have eR : G.edgeCountIn R.toList=0 := by rw [←rEq]; exact empty_pair cdAbsent
    rw [Finset.union_sdiff_of_subset aIn,eA,eR] at ledger
    omega
  have ac : H.Adj a c := nearly aZ bZ cZ ab ca.symm cb.symm absent
  have bd : H.Adj b d := nearly bZ aZ dZ ab.symm db.symm da.symm (fun e=>absent (H.symmetric e))
  exact avoid ((fourShoreCycle% Erdos556External.C5NeighbourhoodExterior.cycle)
    G a c d b x ac cdEdge (H.symmetric bd) (H.symmetric xb) xa
    da.symm ab cb (fun eq=>outside (eq ▸ cZ)) (fun eq=>outside (eq ▸ dZ)))

#print axioms contact_adjacent
end Erdos556External.C5FourShoreStrong
