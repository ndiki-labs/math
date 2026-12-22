module
import all C5ExteriorDissociation

/-! Edges in the exterior either touch a zero row or are contained in
the single rows. A cap on the whole-graph degree bounds the first term. -/
namespace Erdos556External.C5ExteriorIncidentBudget

open RamseyC12 C12ShortCircumference C5NeighbourhoodEdges
open C5NeighbourhoodExterior C5NeighbourhoodReserve C5NeighbourhoodBudget
open scoped BigOperators
set_option autoImplicit false

private theorem across {n : Nat} (G : Graph n) (A B : Finset (Fin n)) :
    G.cutCount A.toList B.toList = ∑ x∈A, G.degreeIn B.toList x := by
  unfold Graph.cutCount
  simpa using (List.sum_toFinset (G.degreeIn B.toList) A.nodup_toList).symm

theorem incident_le {n : Nat} (G : Graph n) (S T : Finset (Fin n))
    (disjoint : Disjoint S T) (d : Nat) (cap : ∀ x∈S, G.degree x≤d) :
    2*G.edgeCountIn S.toList+G.cutCount S.toList T.toList≤S.card*d := by
  classical
  have localDegree (x : Fin n) (hx : x∈S) :
      G.degreeIn S.toList x+G.degreeIn T.toList x≤d := by
    rw [degree_card,degree_card]
    have split : Disjoint (S.filter (fun y=>G.adj x y=true)) (T.filter (fun y=>G.adj x y=true)) :=
      disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [←Finset.card_union_of_disjoint split]
    have bound := C12AnchorCutBudget.whole G x
    exact (Finset.card_le_card (by
      intro y hy
      have edge : G.adj x y=true :=
        (Finset.mem_union.mp hy).elim (fun hs=>(Finset.mem_filter.mp hs).2)
          (fun ht=>(Finset.mem_filter.mp ht).2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge⟩)).trans
      (bound.trans_le (cap x hx))
  have sum := Finset.sum_le_sum (s:=S) localDegree
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul] at sum
  have handshake := G.degree_sum S.toList
  change (S.toList.map (G.degreeIn S.toList)).sum=2*G.edgeCountIn S.toList at handshake
  rw [←List.sum_toFinset (G.degreeIn S.toList) S.nodup_toList] at handshake
  simp at handshake
  rw [←across G S T,handshake] at sum
  exact sum

theorem exterior_cap {n : Nat} (G : Graph n) (v : Fin n) (avoid : ¬ G.ContainsCycle 5)
    (d : Nat) (degree : ∀ x, G.degree x≤d) :
    G.edgeCountIn (exterior G v).toList≤(zeroRows G v).card*d+
      G.edgeCountIn (singleRows G v).toList := by
  classical
  let E := exterior G v
  let Z := zeroRows G v
  let M := multiple G v
  let L := singleRows G v
  let P := E \ Z
  have outM : M⊆E := Finset.filter_subset _ _
  have outL (x : Fin n) (hx : x∈L) : x∈E :=
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
  have outZ : Z⊆E := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have pSet : M∪L=P := by
    ext x
    constructor
    · intro h
      rcases Finset.mem_union.mp h with hx|hx
      · exact Finset.mem_sdiff.mpr ⟨outM hx, fun hz=>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2 hx⟩
      exact Finset.mem_sdiff.mpr ⟨outL x hx,(Finset.mem_sdiff.mp hx).2⟩
    intro h
    obtain ⟨inE,out⟩ := Finset.mem_sdiff.mp h
    by_cases hm : x∈M
    · exact Finset.mem_union_left _ hm
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨inE,hm⟩,out⟩)
  have sepML : Disjoint M L :=
    Finset.disjoint_left.mpr (fun _ hm hl=>(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hl).1).2 hm)
  have positiveM (x : Fin n) (hx : x∈M) : (row G v x).Nonempty :=
    Finset.card_pos.mp (by have count := (Finset.mem_filter.mp hx).2; omega)
  have positiveL (x : Fin n) (hx : x∈L) : (row G v x).Nonempty :=
    Finset.card_pos.mp (by rw [C5ExteriorSingles.single_size G v x hx]; decide)
  have emptyM : G.edgeCountIn M.toList=0 := by
    apply no_edges G M.toList
    intro a ha b hb
    have bM := Finset.mem_toList.mp hb
    exact Bool.eq_false_of_not_eq_true (C5ExteriorSingles.nonlink_of_multiple G v avoid
      (Finset.mem_toList.mp ha) (outM bM) (positiveM b bM))
  have emptyML : G.cutCount M.toList L.toList=0 := by
    apply G.cutCount_zero
    intro a ha b hb
    have bL := Finset.mem_toList.mp hb
    exact Bool.eq_false_of_not_eq_true (C5ExteriorSingles.nonlink_of_multiple G v avoid
      (Finset.mem_toList.mp ha) (outL b bL) (positiveL b bL))
  have eqP := edge_split G M L sepML
  rw [pSet, emptyM, emptyML, Nat.zero_add, Nat.add_zero] at eqP
  have sepZP : Disjoint Z P :=
    Finset.disjoint_left.mpr (fun _ hz hp => (Finset.mem_sdiff.mp hp).2 hz)
  have covers : Z∪P=E := by
    ext x
    by_cases hx : x∈Z
    · simp [hx,outZ hx]
    simp [P,hx]
  have eqE := edge_split G Z P sepZP
  rw [covers,eqP] at eqE
  have charge := incident_le G Z P sepZP d (fun x _ => degree x)
  change G.edgeCountIn E.toList≤Z.card*d+G.edgeCountIn L.toList
  omega

#print axioms incident_le
#print axioms exterior_cap
end Erdos556External.C5ExteriorIncidentBudget
