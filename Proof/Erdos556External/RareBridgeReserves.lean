module
import all Erdos556External.DefectEndpointCleaning

/-! Private #556, Christian Hissibini.
r85 IMPAIRS-HALL-SUPPORTS-ET-PONTS-RARES.md, "Deux séparateurs donnent
des réserves presque complètes". Actual cross-codegrees bounded by q in
both colours give opposed reserves with at most2q and q defects on the
same real anchor class. Concentration and partition alignment are upstream.
-/
namespace Erdos556External.RareBridgeReserves

open Erdos556 CommonNeighbourPools

theorem opposed_degrees {N : Nat} (vertices U V : List (Fin N))
    (distinct : vertices.Nodup) (colour : EdgeColouring N) (red green : Fin 3)
    (palette : ∀ w ∈ U++V,∀ x ∈ vertices,colour w x=red ∨ colour w x=green)
    (q : Nat)
    (rareRed : ∀ u ∈ U,∀ v ∈ V,(common vertices colour red u v).length ≤ q)
    (rareGreen : ∀ u ∈ U,∀ v ∈ V,(common vertices colour green u v).length ≤ q)
    (u0 v0 : Fin N) (u0In : u0 ∈ U) (v0In : v0 ∈ V) :
    let X := neighbours vertices colour red u0
    (∀ u ∈ U,X.length ≤ (neighbours X colour red u).length+2*q) ∧
      (∀ v ∈ V,X.length ≤ (neighbours X colour green v).length+q) := by
  let X := neighbours vertices colour red u0
  have xDistinct : X.Nodup := distinct.filter _
  have xInfo : ∀ x ∈ X,x ∈ vertices ∧ colour u0 x=red := by
    intro x hx
    simpa [X,neighbours] using hx
  constructor
  · intro u hu
    change X.length ≤ (neighbours X colour red u).length+2*q
    let bad := X.filter (fun x => decide (colour u x ≠ red))
    have cover : bad ⊆ common vertices colour red u0 v0++common vertices colour green u v0 := by
      intro x hx
      have inX : x ∈ X := (List.mem_filter.mp hx).1
      have notRed : colour u x ≠ red := of_decide_eq_true (List.mem_filter.mp hx).2
      have info := xInfo x inX
      have uGreen := (palette u (List.mem_append_left _ hu) x info.1).resolve_left notRed
      rcases palette v0 (List.mem_append_right _ v0In) x info.1 with vRed | vGreen
      · exact List.mem_append_left _ ((mem_common _ _ _ _ _ _).mpr ⟨info.1,info.2,vRed⟩)
      · exact List.mem_append_right _ ((mem_common _ _ _ _ _ _).mpr ⟨info.1,uGreen,vGreen⟩)
    have badDistinct : bad.Nodup := xDistinct.filter _
    have count := badDistinct.length_le_of_subset cover
    have redBound := rareRed u0 u0In v0 v0In
    have greenBound := rareGreen u hu v0 v0In
    have split := DefectEndpointCleaning.degree_defect_sum X colour red u
    change (neighbours X colour red u).length+bad.length=X.length at split
    rw [List.length_append] at count
    omega
  · intro v hv
    change X.length ≤ (neighbours X colour green v).length+q
    let bad := X.filter (fun x => decide (colour v x ≠ green))
    have cover : bad ⊆ common vertices colour red u0 v := by
      intro x hx
      have info := xInfo x (List.mem_filter.mp hx).1
      have notGreen : colour v x ≠ green := of_decide_eq_true (List.mem_filter.mp hx).2
      have vRed := (palette v (List.mem_append_right _ hv) x info.1).resolve_right notGreen
      exact (mem_common _ _ _ _ _ _).mpr ⟨info.1,info.2,vRed⟩
    have badDistinct : bad.Nodup := xDistinct.filter _
    have count := badDistinct.length_le_of_subset cover
    have bound := rareRed u0 u0In v hv
    have split := DefectEndpointCleaning.degree_defect_sum X colour green v
    change (neighbours X colour green v).length+bad.length=X.length at split
    omega

theorem anchor_size_from_opposite_degree {N : Nat} (vertices : List (Fin N))
    (distinct : vertices.Nodup) (colour : EdgeColouring N) (red green : Fin 3)
    (u v : Fin N) (paletteU : ∀ x ∈ vertices,colour u x=red ∨ colour u x=green) :
    (neighbours vertices colour green v).length ≤
      (common vertices colour green u v).length+(neighbours vertices colour red u).length := by
  have cover : neighbours vertices colour green v ⊆
      common vertices colour green u v++neighbours vertices colour red u := by
    intro x hx
    have info : x ∈ vertices ∧ colour v x=green := by simpa [neighbours] using hx
    rcases paletteU x info.1 with uRed | uGreen
    · exact List.mem_append_right _ (by simp [neighbours,info.1,uRed])
    · exact List.mem_append_left _ ((mem_common _ _ _ _ _ _).mpr ⟨info.1,uGreen,info.2⟩)
  have neighbourDistinct : (neighbours vertices colour green v).Nodup := distinct.filter _
  have count := neighbourDistinct.length_le_of_subset cover
  simpa only [List.length_append] using count

#check opposed_degrees
#print axioms opposed_degrees
#check anchor_size_from_opposite_degree
#print axioms anchor_size_from_opposite_degree

end Erdos556External.RareBridgeReserves
