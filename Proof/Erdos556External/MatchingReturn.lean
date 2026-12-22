module
import all Erdos556External.MatchingStitch
import all Erdos556External.UniformReturnBudget

/-! Private #556, Christian Hissibini.
r85 one-large-block return from f disjoint actual edges. Common witnesses
join the edges; two more distinct witnesses give the end attachments.
The remaining witnesses close the return, counting only the actual2f
anchor vertices of the matching as forbidden, never its witness bridges.
-/
namespace Erdos556External.MatchingReturn

open Erdos556 Erdos556Splices CommonNeighbourPools DistinctRepresentatives MatchingStitch

theorem pair_endpoints {V : Type u} (pairs : List (V × V)) (p : V × V) (member : p ∈ pairs) :
    p.1 ∈ endpoints pairs ∧ p.2 ∈ endpoints pairs := by
  constructor <;> apply List.mem_flatMap.mpr <;> exact ⟨p,member,by simp⟩

theorem matching_path {N : Nat} (pairs : List (Fin N × Fin N)) (family : List (Fin N))
    (nonempty : pairs ≠ []) (matching : (endpoints pairs).Nodup) (familyDistinct : family.Nodup)
    (apart : Disjoint (endpoints pairs) family)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (edges : ∀ p ∈ pairs,colour p.1 p.2=c)
    (codegrees : ∀ a ∈ endpoints pairs,∀ b ∈ endpoints pairs,
      pairs.length+1 ≤ (common family colour c a b).length) :
    ∃ bridges : List (Fin N),∃ u v : Fin N,
      bridges.Nodup ∧ bridges ⊆ family ∧ bridges.length+1=pairs.length ∧
      Simple (fun x y => colour x y=c) (stitch pairs bridges) ∧
      u ∈ family ∧ v ∈ family ∧ u ∉ bridges ∧ v ∉ bridges ∧ u ≠ v ∧
      colour (pairs.getLast nonempty).2 u=c ∧ colour v (pairs.head nonempty).1=c := by
  classical
  have positive : 0 < pairs.length := List.length_pos_iff.mpr nonempty
  let choices := fun i : Fin (pairs.length-1) => common family colour c
    (pairs[i.val]'(by omega)).2 (pairs[i.val+1]'(by omega)).1
  have choiceEnough : ∀ i,pairs.length-1 ≤ (choices i).length := by
    intro i
    have left := (pair_endpoints pairs _ (List.getElem_mem (by omega : i.val < pairs.length))).2
    have right := (pair_endpoints pairs _ (List.getElem_mem (by omega : i.val+1 < pairs.length))).1
    have bound := codegrees _ left _ right
    change pairs.length-1 ≤ (common family colour c _ _).length
    omega
  obtain ⟨chosen,chosenDistinct,chosenMember⟩ := select (pairs.length-1) choices
    (fun i => common_distinct _ _ _ _ _ familyDistinct) choiceEnough
  let bridges := List.ofFn chosen
  have bridgeLength : bridges.length=pairs.length-1 := List.length_ofFn
  have bridgeDistinct : bridges.Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj equal
    have same : chosen ⟨i,by omega⟩=chosen ⟨j,by omega⟩ := by
      simpa only [bridges,List.getElem_ofFn] using equal
    exact congrArg Fin.val (chosenDistinct same)
  have bridgeSubset : bridges ⊆ family := by
    intro w hw
    obtain ⟨i,equal⟩ := List.mem_ofFn.mp hw
    rw [← equal]
    exact ((mem_common _ _ _ _ _ _).mp (chosenMember i)).1
  have allDistinct : (endpoints pairs++bridges).Nodup := List.nodup_append.mpr
    ⟨matching,bridgeDistinct,fun x hx y hy => apart x hx y (bridgeSubset hy)⟩
  have chain : Chain (fun x y => colour x y=c) (stitch pairs bridges) :=
    stitch_chain _ pairs bridges nonempty (by omega) edges (by
      intro i hi
      have member := chosenMember ⟨i,by omega⟩
      have transition := common_transition family colour symmetric c _ _ _ member
      simpa only [bridges,List.getElem_ofFn] using transition)
  have firstIn := (pair_endpoints pairs _ (List.head_mem nonempty)).1
  have lastIn := (pair_endpoints pairs _ (List.getLast_mem nonempty)).2
  have lastEnough := codegrees _ lastIn _ lastIn
  obtain ⟨u,uMember,uFresh⟩ := ThreeTransitions.chooseFresh
    (common family colour c (pairs.getLast nonempty).2 (pairs.getLast nonempty).2)
    bridges (common_distinct _ _ _ _ _ familyDistinct) (by omega)
  have firstEnough := codegrees _ firstIn _ firstIn
  obtain ⟨v,vMember,vFresh⟩ := ThreeTransitions.chooseFresh
    (common family colour c (pairs.head nonempty).1 (pairs.head nonempty).1)
    (u::bridges) (common_distinct _ _ _ _ _ familyDistinct) (by simp; omega)
  have uInfo := (mem_common _ _ _ _ _ _).mp uMember
  have vInfo := (mem_common _ _ _ _ _ _).mp vMember
  refine ⟨bridges,u,v,bridgeDistinct,bridgeSubset,by omega,
    ⟨(stitch_perm pairs bridges).symm.nodup allDistinct,chain⟩,
    uInfo.1,vInfo.1,uFresh,?_,?_,uInfo.2.1,(symmetric v _).trans vInfo.2.1⟩
  · exact fun hv => vFresh (List.mem_cons_of_mem u hv)
  · intro equal
    exact vFresh (by simp [equal])

theorem cycle_from_matching {N m a f : Nat} (positive : 1 ≤ f)
    (exactLength : 2*a+f=2*m+1) (connectors : f+1 ≤ a/2)
    (vertices family : List (Fin N)) (pairs : List (Fin N × Fin N))
    (verticesDistinct : vertices.Nodup) (familyDistinct : family.Nodup)
    (familySize : family.length=a) (matchingSize : pairs.length=f)
    (matching : (endpoints pairs).Nodup) (inside : endpoints pairs ⊆ vertices)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (outside : ∀ w ∈ family,∀ x ∈ vertices,w ≠ x)
    (edges : ∀ p ∈ pairs,colour p.1 p.2=c)
    (codegrees : ∀ x ∈ endpoints pairs,∀ y ∈ endpoints pairs,
      a/2 ≤ (common family colour c x y).length)
    (degree : ∀ w ∈ family,vertices.length ≤ (neighbours vertices colour c w).length+6)
    (capacity : a+f+12 ≤ vertices.length) :
    MonochromaticCycle (2*m+1) colour := by
  classical
  have nonempty : pairs ≠ [] := by intro empty; simp [empty] at matchingSize; omega
  obtain ⟨bridges,u,v,bridgeDistinct,bridgeSubset,bridgeCount,simple,uIn,vIn,uFresh,vFresh,uv,exit,enter⟩ :=
    matching_path pairs family nonempty matching familyDistinct
      (fun x hx w hw => (outside w hw x (inside hx)).symm) colour symmetric c edges
      (by intro x hx y hy; have bound := codegrees x hx y hy; omega)
  let joined := stitch pairs bridges
  have joinedPerm : joined.Perm (endpoints pairs++bridges) := stitch_perm pairs bridges
  have endpointCount := endpoints_length pairs
  have joinedLength : joined.length=(3*f-2)+1 := by
    have length := joinedPerm.length_eq
    rw [List.length_append] at length
    omega
  let path := IndexedPaths.ofList joined simple joinedLength
  let remaining := available family bridges
  have remainingDistinct : remaining.Nodup := familyDistinct.filter _
  have remainingMember : ∀ w,w ∈ remaining ↔ w ∈ family ∧ w ∉ bridges := fun w => mem_available w _ _
  have enoughRemaining : a-f+1 ≤ remaining.length := by
    have budget := available_budget family bridges familyDistinct
    change family.length ≤ remaining.length+bridges.length at budget
    omega
  have pathMember : ∀ i,path.vertex i ∈ endpoints pairs++bridges :=
    fun i => joinedPerm.mem_iff.mp (List.getElem_mem _)
  have pathFresh : ∀ i,∀ w ∈ remaining,path.vertex i ≠ w := by
    intro i w hw
    have info := (remainingMember w).mp hw
    rcases List.mem_append.mp (pathMember i) with endpoint | bridge
    · exact (outside w info.1 _ (inside endpoint)).symm
    · intro equal
      exact info.2 (equal ▸ bridge)
  have cover : ∀ i,path.vertex i ∈ vertices → path.vertex i ∈ endpoints pairs := by
    intro i hi
    rcases List.mem_append.mp (pathMember i) with endpoint | bridge
    · exact endpoint
    · exact False.elim (outside _ (bridgeSubset bridge) _ hi rfl)
  have first : path.vertex ⟨0,by omega⟩=(pairs.head nonempty).1 := by
    apply IndexedPaths.ofList_first
    cases pairs with
    | nil => exact False.elim (nonempty rfl)
    | cons p ps => exact stitch_first p ps bridges
  have last : path.vertex ⟨3*f-2,by omega⟩=(pairs.getLast nonempty).2 := by
    have lastPair := stitch_last pairs bridges nonempty bridgeCount
    rw [List.getLast?_eq_getLast nonempty] at lastPair
    have lastPath := IndexedPaths.ofList_last joined simple joinedLength (by omega)
      (pairs.getLast nonempty).2 (by simpa only [Option.map_some] using lastPair)
    simpa only [show (3*f-2)+1-1=3*f-2 by omega] using lastPath
  exact UniformReturnBudget.close_from_budget (D := 3*f-2) (k := a-f+1) (by omega) (by omega)
    vertices remaining (endpoints pairs) verticesDistinct remainingDistinct enoughRemaining colour symmetric c path
    (fun w hw x hx => outside w ((remainingMember w).mp hw).1 x hx) pathFresh
    (fun w hw => degree w ((remainingMember w).mp hw).1) (by omega) cover
    u v ((remainingMember u).mpr ⟨uIn,uFresh⟩) ((remainingMember v).mpr ⟨vIn,vFresh⟩) uv
    (by rw [last]; exact exit) (by rw [first]; exact enter)

#check pair_endpoints
#print axioms pair_endpoints
#check matching_path
#print axioms matching_path
#check cycle_from_matching
#print axioms cycle_from_matching

end Erdos556External.MatchingReturn
