module
import all Erdos556External.BoundedDefectReturn
import all Erdos556External.BridgeOrders

/-! Private #556, Christian Hissibini.
Two real disjoint cross edges and an actual clique in the second class
construct a path of exactly D edges, with both ends in the first class.
Fresh endpoint witnesses are chosen, then the bounded-defect return is
constructed. A clique/path is not silently granted by a length bound.
-/
namespace Erdos556External.TwoCliqueCrossReturn

open Erdos556 Erdos556Splices CommonNeighbourPools

theorem cycle_from_cross_edges {N D k m : Nat} (three : 3 ≤ D) (two : 2 ≤ k) (atMost : k ≤ m)
    (exactLength : D+2*k=2*m+1)
    (anchors clique family : List (Fin N)) (anchorDistinct : anchors.Nodup)
    (cliqueDistinct : clique.Nodup) (familyDistinct : family.Nodup)
    (enoughClique : D-1 ≤ clique.length) (enoughFamily : k ≤ family.length)
    (apart : Disjoint anchors clique)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (complete : ∀ a ∈ clique,∀ b ∈ clique,a ≠ b → colour a b=c)
    (outside : ∀ w ∈ family,∀ x ∈ anchors++clique,w ≠ x)
    (degree : ∀ w ∈ family,anchors.length ≤ (neighbours anchors colour c w).length+6)
    (capacity : 2*m+1-k+12 ≤ anchors.length)
    (x z y t : Fin N) (xIn : x ∈ anchors) (zIn : z ∈ anchors)
    (yIn : y ∈ clique) (tIn : t ∈ clique) (xz : x ≠ z) (yt : y ≠ t)
    (firstEdge : colour x y=c) (lastEdge : colour z t=c)
    (xDegree : 2 ≤ (neighbours family colour c x).length)
    (zDegree : 2 ≤ (neighbours family colour c z).length) :
    MonochromaticCycle (2*m+1) colour := by
  obtain ⟨order,orderDistinct,size,subset,first,last⟩ :=
    UniformAlternating.prescribed_order clique cliqueDistinct (D-1) (by omega) enoughClique y t yIn tIn yt
  have orderSimple : Simple (fun a b => colour a b=c) order :=
    ⟨orderDistinct,BridgeOrders.complete_chain clique order _ orderDistinct subset complete⟩
  have xOrder : Disjoint [x] order := by
    intro a ha b hb
    have ax : a=x := by simpa using ha
    subst a
    exact apart x xIn b (subset hb)
  have beginning := joinSimple (show Simple (fun a b => colour a b=c) [x] from ⟨by simp,.single x⟩)
    orderSimple rfl first firstEdge xOrder
  have endOfBeginning : ([x]++order).getLast?=some t := by
    simp only [List.getLast?_append,last]
    rfl
  have zApart : Disjoint ([x]++order) [z] := by
    intro a ha b hb
    have bz : b=z := by simpa using hb
    subst b
    rcases List.mem_append.mp ha with atX | inOrder
    · have ax : a=x := by simpa using atX
      simpa only [ax] using xz
    · exact (apart z zIn a (subset inOrder)).symm
  have wholeSimple := joinSimple beginning
    (show Simple (fun a b => colour a b=c) [z] from ⟨by simp,.single z⟩)
    endOfBeginning rfl ((symmetric t z).trans lastEdge) zApart
  let whole := [x]++order++[z]
  have length : whole.length=D+1 := by simp only [whole,List.length_append,List.length_cons,List.length_nil]; omega
  let path := IndexedPaths.ofList whole wholeSimple length
  have wholeSubset : whole ⊆ anchors++clique := by
    intro a ha
    rcases List.mem_append.mp ha with before | atZ
    · rcases List.mem_append.mp before with atX | inOrder
      · have ax : a=x := by simpa using atX
        exact List.mem_append_left _ (ax ▸ xIn)
      · exact List.mem_append_right _ (subset inOrder)
    · have az : a=z := by simpa using atZ
      exact List.mem_append_left _ (az ▸ zIn)
  have pathFirst : path.vertex ⟨0,by omega⟩=x :=
    IndexedPaths.ofList_first whole wholeSimple length (by omega) x rfl
  have pathLast : path.vertex ⟨D,by omega⟩=z := by
    have lastVertex := IndexedPaths.ofList_last whole wholeSimple length (by omega) z List.getLast?_concat
    simpa only [show D+1-1=D by omega] using lastVertex
  obtain ⟨u,uIn,_⟩ := ThreeTransitions.chooseFresh (neighbours family colour c z) []
    (familyDistinct.filter _) (by simp; omega)
  obtain ⟨v,vIn,vFresh⟩ := ThreeTransitions.chooseFresh (neighbours family colour c x) [u]
    (familyDistinct.filter _) (by simp; omega)
  have uInfo : u ∈ family ∧ colour z u=c := by simpa [neighbours] using uIn
  have vInfo : v ∈ family ∧ colour x v=c := by simpa [neighbours] using vIn
  exact BoundedDefectReturn.close_single_path two atMost exactLength anchors family
    anchorDistinct familyDistinct enoughFamily colour symmetric c path
    (fun w hw a ha => outside w hw a (List.mem_append_left _ ha))
    (fun i w hw => (outside w hw _ (wholeSubset (List.getElem_mem _))).symm) degree capacity
    u v uInfo.1 vInfo.1 (by intro equal; exact vFresh (by simp [equal]))
    (by rw [pathLast]; exact uInfo.2) (by rw [pathFirst]; exact (symmetric v x).trans vInfo.2)

#check cycle_from_cross_edges
#print axioms cycle_from_cross_edges

end Erdos556External.TwoCliqueCrossReturn
