module
import all Erdos556External.UniformAlternating

/-! Private #556, Christian Hissibini.
r85 "Une arête de parité": X consists of vertices with at most one
green neighbour in W. The red codegree is counted on the actual W and
an internal red edge constructs a forbidden odd cycle. Thus X is green
complete under the explicitly supplied internal two-colour palette.
-/
namespace Erdos556External.LowOppositeClique

open Erdos556 CommonNeighbourPools

theorem palette_degree_cover {N : Nat} (vertices : List (Fin N))
    (colour : EdgeColouring N) (red green : Fin 3) (u : Fin N)
    (palette : ∀ w ∈ vertices,colour u w=red ∨ colour u w=green) :
    vertices.length ≤ (neighbours vertices colour red u).length+
      (neighbours vertices colour green u).length := by
  have full : vertices.filter (fun w => decide (colour u w=red) || decide (colour u w=green))=vertices := by
    apply List.filter_eq_self.mpr
    intro w hw
    rcases palette w hw with r | g
    · simp [r]
    · simp [g]
  have count := FiniteReserves.filter_or_bound vertices
    (fun w => decide (colour u w=red)) (fun w => decide (colour u w=green))
  rw [full] at count
  exact count

theorem common_from_few_opposite {N : Nat} (vertices : List (Fin N))
    (colour : EdgeColouring N) (red green : Fin 3) (u v : Fin N)
    (uPalette : ∀ w ∈ vertices,colour u w=red ∨ colour u w=green)
    (vPalette : ∀ w ∈ vertices,colour v w=red ∨ colour v w=green)
    (uFew : (neighbours vertices colour green u).length ≤ 1)
    (vFew : (neighbours vertices colour green v).length ≤ 1) :
    vertices.length ≤ (common vertices colour red u v).length+2 := by
  have uCover := palette_degree_cover vertices colour red green u uPalette
  have vCover := palette_degree_cover vertices colour red green v vPalette
  have overlap := degree_intersection vertices colour red u v
  omega

theorem clique_of_no_odd_cycle {N m : Nat} (positive : 0 < m)
    (vertices family : List (Fin N)) (verticesDistinct : vertices.Nodup)
    (familyDistinct : family.Nodup) (enoughFamily : m+1 ≤ family.length)
    (enoughVertices : m+2 ≤ vertices.length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3)
    (outside : ∀ u ∈ family,∀ x ∈ vertices,u ≠ x)
    (cutPalette : ∀ u ∈ family,∀ w ∈ vertices,colour u w=red ∨ colour u w=green)
    (internalPalette : ∀ u ∈ family,∀ v ∈ family,u ≠ v → colour u v=red ∨ colour u v=green)
    (few : ∀ u ∈ family,(neighbours vertices colour green u).length ≤ 1)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    ∀ u ∈ family,∀ v ∈ family,u ≠ v → colour u v=green := by
  intro u hu v hv different
  rcases internalPalette u hu v hv different with redEdge | greenEdge
  · apply False.elim
    apply cycleFree
    apply UniformAlternating.cycle_from_internal_edge positive vertices family verticesDistinct
      familyDistinct enoughFamily colour symmetric red outside ?_ u v hu hv different redEdge
    intro a ha b hb _
    have degree := common_from_few_opposite vertices colour red green a b
      (cutPalette a ha) (cutPalette b hb) (few a ha) (few b hb)
    omega
  · exact greenEdge

#check palette_degree_cover
#print axioms palette_degree_cover
#check common_from_few_opposite
#print axioms common_from_few_opposite
#check clique_of_no_odd_cycle
#print axioms clique_of_no_odd_cycle

end Erdos556External.LowOppositeClique
