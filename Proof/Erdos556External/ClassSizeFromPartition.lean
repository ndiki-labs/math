module
import all Erdos556External.DefectEndpointCleaning

/-! Private #556, Christian Hissibini. Actual degree counts on a real
three-way partition give lower bounds on both assigned classes after
discarding ambiguous anchors. No estimate is transported to a witness view.
-/
namespace Erdos556External.ClassSizeFromPartition

open Erdos556 CommonNeighbourPools

theorem opposite_degree_bound {N : Nat} (vertices : List (Fin N)) (distinct : vertices.Nodup)
    (colour : EdgeColouring N) (wanted other : Fin 3) (different : wanted ≠ other)
    (w : Fin N) (d : Nat)
    (few : vertices.length ≤ (neighbours vertices colour wanted w).length+d) :
    (neighbours vertices colour other w).length ≤ d := by
  let bad := vertices.filter (fun x => decide (colour w x ≠ wanted))
  have cover : neighbours vertices colour other w ⊆ bad := by
    intro x hx
    have info : x ∈ vertices ∧ colour w x=other := by simpa [neighbours] using hx
    have notWanted : colour w x ≠ wanted := by intro equal; exact different (equal.symm.trans info.2)
    simp [bad,info.1,notWanted]
  have neighbourDistinct : (neighbours vertices colour other w).Nodup := distinct.filter _
  have count := neighbourDistinct.length_le_of_subset cover
  have split := DefectEndpointCleaning.degree_defect_sum vertices colour wanted w
  change (neighbours vertices colour wanted w).length+bad.length=vertices.length at split
  omega

theorem class_size_bounds {N : Nat} (vertices X Y D : List (Fin N))
    (distinct : vertices.Nodup) (partition : (X++Y++D).Perm vertices)
    (colour : EdgeColouring N) (red green : Fin 3) (different : red ≠ green)
    (w : Fin N) (d error : Nat)
    (redBand : 1000*vertices.length ≤ 2000*(neighbours vertices colour red w).length+error)
    (greenBand : 1000*vertices.length ≤ 2000*(neighbours vertices colour green w).length+error)
    (redDegree : X.length ≤ (neighbours X colour red w).length+d)
    (greenDegree : Y.length ≤ (neighbours Y colour green w).length+d) :
    1000*vertices.length ≤ 2000*(X.length+d+D.length)+error ∧
      1000*vertices.length ≤ 2000*(Y.length+d+D.length)+error := by
  have parts := List.nodup_append.mp (partition.symm.nodup distinct)
  have xy := List.nodup_append.mp parts.1
  have redInY := opposite_degree_bound Y xy.2.1 colour green red different.symm w d greenDegree
  have greenInX := opposite_degree_bound X xy.1 colour red green different w d redDegree
  have redCount := (partition.filter (fun x => decide (colour w x=red))).length_eq
  have greenCount := (partition.filter (fun x => decide (colour w x=green))).length_eq
  change (neighbours (X++Y++D) colour red w).length=(neighbours vertices colour red w).length at redCount
  change (neighbours (X++Y++D) colour green w).length=(neighbours vertices colour green w).length at greenCount
  simp only [neighbours,List.filter_append,List.length_append] at redCount greenCount
  change (neighbours X colour red w).length+(neighbours Y colour red w).length+
    (neighbours D colour red w).length=(neighbours vertices colour red w).length at redCount
  change (neighbours X colour green w).length+(neighbours Y colour green w).length+
    (neighbours D colour green w).length=(neighbours vertices colour green w).length at greenCount
  have redX : (neighbours X colour red w).length ≤ X.length := List.length_filter_le _ _
  have greenY : (neighbours Y colour green w).length ≤ Y.length := List.length_filter_le _ _
  have redD : (neighbours D colour red w).length ≤ D.length := List.length_filter_le _ _
  have greenD : (neighbours D colour green w).length ≤ D.length := List.length_filter_le _ _
  exact ⟨by omega,by omega⟩

#check opposite_degree_bound
#print axioms opposite_degree_bound
#check class_size_bounds
#print axioms class_size_bounds

end Erdos556External.ClassSizeFromPartition
