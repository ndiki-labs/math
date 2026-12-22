module
import all Erdos556External.MatchingReturn

/-! Private #556, Christian Hissibini. General bounded-defect version of
the actual matching return. The six-defect proof and receipts are preserved.
The absorption branch uses a source-selected defect tolerance d. -/
namespace Erdos556External.GeneralDefectMatchingReturn
open Erdos556 Erdos556Splices CommonNeighbourPools DistinctRepresentatives MatchingStitch

theorem cycle {N m a f d : Nat} (positive : 1 ≤ f)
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
    (degree : ∀ w ∈ family,vertices.length ≤ (neighbours vertices colour c w).length+d)
    (capacity : a+f+2*d ≤ vertices.length) :
    MonochromaticCycle (2*m+1) colour := by
  classical
  have nonempty : pairs ≠ [] := by intro empty; simp [empty] at matchingSize; omega
  obtain ⟨bridges,u,v,bridgeDistinct,bridgeSubset,bridgeCount,simple,uIn,vIn,uFresh,vFresh,uv,exit,enter⟩ :=
    MatchingReturn.matching_path pairs family nonempty matching familyDistinct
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

#check cycle
#print axioms cycle
end Erdos556External.GeneralDefectMatchingReturn
