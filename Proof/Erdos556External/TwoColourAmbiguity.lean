module
import all Erdos556External.UniformStrongPathReturn
import all Erdos556External.MaximalReservePaths

/-! Private #556, Christian Hissibini.
r85 absorption of an initial block of at most six witnesses. A real
path of D edges whose endpoints each see two witnesses would close the
uniform-codegree return. The actual intersection of the two sets of
eligible anchors therefore has at most2D vertices on each cleaned side.
-/
namespace Erdos556External.TwoColourAmbiguity

open Erdos556 Erdos556Splices CommonNeighbourPools

theorem path_edges_lt {N D k m : Nat} (positive : 1 ≤ D) (two : 2 ≤ k)
    (exactLength : D+2*k=2*m+1)
    (vertices family path : List (Fin N)) (verticesDistinct : vertices.Nodup)
    (familyDistinct : family.Nodup) (enoughFamily : k ≤ family.length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (outside : ∀ w ∈ family,∀ x ∈ vertices,w ≠ x)
    (codegrees : ∀ u ∈ family,∀ v ∈ family,u ≠ v → k+D ≤ (common vertices colour c u v).length)
    (simple : Simple (fun x y => colour x y=c) path) (subset : path ⊆ vertices)
    (eligible : ∀ x ∈ path,2 ≤ (neighbours family colour c x).length)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) : path.length-1 < D := by
  apply Nat.lt_of_not_ge
  intro long
  obtain ⟨short,shortSimple,sublist,_,size⟩ := MaximalReservePaths.exact_truncation
    (fun x y => colour x y=c) path simple D long
  have length : short.length=D+1 := size (by omega)
  let inside := IndexedPaths.ofList short shortSimple length
  have member : ∀ i,inside.vertex i ∈ path := fun i => sublist.subset (List.getElem_mem _)
  have firstDegree : 2 ≤ (neighbours family colour c (inside.vertex ⟨0,by omega⟩)).length :=
    eligible _ (member ⟨0,by omega⟩)
  have lastDegree : 2 ≤ (neighbours family colour c (inside.vertex ⟨D,by omega⟩)).length :=
    eligible _ (member ⟨D,by omega⟩)
  obtain ⟨u,uMember,_⟩ := ThreeTransitions.chooseFresh
    (neighbours family colour c (inside.vertex ⟨D,by omega⟩)) [] (familyDistinct.filter _) (by simp; omega)
  obtain ⟨v,vMember,vFresh⟩ := ThreeTransitions.chooseFresh
    (neighbours family colour c (inside.vertex ⟨0,by omega⟩)) [u] (familyDistinct.filter _)
    (by simpa only [List.length_cons,List.length_nil] using Nat.lt_of_lt_of_le (by decide : 1 < 2) firstDegree)
  have uInfo : u ∈ family ∧ colour (inside.vertex ⟨D,by omega⟩) u=c := by
    exact ⟨(List.mem_filter.mp uMember).1,of_decide_eq_true (List.mem_filter.mp uMember).2⟩
  have vInfo : v ∈ family ∧ colour (inside.vertex ⟨0,by omega⟩) v=c := by
    exact ⟨(List.mem_filter.mp vMember).1,of_decide_eq_true (List.mem_filter.mp vMember).2⟩
  apply cycleFree
  exact UniformStrongPathReturn.cycle_from_path two exactLength vertices family verticesDistinct familyDistinct
    enoughFamily colour symmetric c inside outside
    (fun i w hw => (outside w hw _ (subset (member i))).symm) codegrees
    u v uInfo.1 vInfo.1 (by intro equal; exact vFresh (by simp [equal])) uInfo.2
    ((symmetric v _).trans vInfo.2)

def ambiguous {N : Nat} (side family : List (Fin N)) (colour : EdgeColouring N) (red green : Fin 3) :=
  side.filter (fun x => decide (2 ≤ (neighbours family colour red x).length) &&
    decide (2 ≤ (neighbours family colour green x).length))

theorem ambiguity_bound {N D k m : Nat} (positive : 1 ≤ D) (two : 2 ≤ k)
    (exactLength : D+2*k=2*m+1)
    (vertices side family : List (Fin N)) (verticesDistinct : vertices.Nodup)
    (sideDistinct : side.Nodup) (familyDistinct : family.Nodup) (enoughFamily : k ≤ family.length)
    (sideSubset : side ⊆ vertices)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (red green : Fin 3)
    (outside : ∀ w ∈ family,∀ x ∈ vertices,w ≠ x)
    (palette : ∀ x ∈ side,∀ y ∈ side,x ≠ y → colour x y=red ∨ colour x y=green)
    (codegrees : ∀ u ∈ family,∀ v ∈ family,u ≠ v →
      k+D ≤ (common vertices colour red u v).length ∧ k+D ≤ (common vertices colour green u v).length)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    (ambiguous side family colour red green).length ≤ 2*D := by
  let both := ambiguous side family colour red green
  have info : ∀ x,x ∈ both ↔ x ∈ side ∧ 2 ≤ (neighbours family colour red x).length ∧
      2 ≤ (neighbours family colour green x).length := by intro x; simp [both,ambiguous,Bool.and_eq_true]
  have bothSubset : both ⊆ side := fun _ hx => ((info _).mp hx).1
  obtain ⟨P,Q,perm,pSimple,qSimple,_,budget⟩ := ComplementaryPathCover.simple_partition both
    (sideDistinct.filter _) colour symmetric red green
    (fun x hx y hy different => palette x (bothSubset hx) y (bothSubset hy) different)
  have pSubset : P ⊆ both := fun _ hx => perm.mem_iff.mp (List.mem_append_left _ hx)
  have qSubset : Q ⊆ both := fun _ hx => perm.mem_iff.mp (List.mem_append_right _ hx)
  have pBound := path_edges_lt positive two exactLength vertices family P verticesDistinct familyDistinct enoughFamily
    colour symmetric red outside (fun u hu v hv diff => (codegrees u hu v hv diff).1) pSimple
    (List.Subset.trans pSubset (List.Subset.trans bothSubset sideSubset))
    (fun x hx => ((info _).mp (pSubset hx)).2.1) cycleFree
  have qBound := path_edges_lt positive two exactLength vertices family Q verticesDistinct familyDistinct enoughFamily
    colour symmetric green outside (fun u hu v hv diff => (codegrees u hu v hv diff).2) qSimple
    (List.Subset.trans qSubset (List.Subset.trans bothSubset sideSubset))
    (fun x hx => ((info _).mp (qSubset hx)).2.2) cycleFree
  change both.length ≤ 2*D
  omega

#check path_edges_lt
#print axioms path_edges_lt
#check ambiguity_bound
#print axioms ambiguity_bound

end Erdos556External.TwoColourAmbiguity
