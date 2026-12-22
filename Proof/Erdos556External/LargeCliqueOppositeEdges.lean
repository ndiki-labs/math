module
import all Erdos556External.CliqueInsertionCaps

/-! Private #556, Christian Hissibini.
r85 large-clique branch: low-red vertices have many common green clique
neighbours. An actual green edge in a red-green pair closes the target
via an actual alternating path; hence that pair is red. The palette is
only demanded on the chosen pair, not silently inside the blue core J.
-/
namespace Erdos556External.LargeCliqueOppositeEdges

open Erdos556 CommonNeighbourPools

theorem force_red_pair {N m : Nat} (positive : 0 < m)
    (vertices family : List (Fin N)) (distinct : vertices.Nodup) (familyDistinct : family.Nodup)
    (enough : m+1 ≤ family.length) (outside : ∀ w ∈ family,∀ x ∈ vertices,w ≠ x)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (red green : Fin 3)
    (commonBound : ∀ w ∈ family,∀ z ∈ family,w ≠ z → m ≤ (common vertices colour green w z).length)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (u v : Fin N) (hu : u ∈ family) (hv : v ∈ family) (different : u ≠ v)
    (palette : colour u v=red ∨ colour u v=green) : colour u v=red := by
  rcases palette with r | g
  · exact r
  · exact False.elim (cycleFree (UniformAlternating.cycle_from_internal_edge positive vertices family distinct
      familyDistinct enough colour symmetric green outside commonBound u v hu hv different g))

theorem force_red_pair_from_defects {N m defect : Nat} (positive : 0 < m)
    (vertices family : List (Fin N)) (distinct : vertices.Nodup) (familyDistinct : family.Nodup)
    (enough : m+1 ≤ family.length) (outside : ∀ w ∈ family,∀ x ∈ vertices,w ≠ x)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (red green : Fin 3)
    (degree : ∀ w ∈ family,vertices.length ≤ (neighbours vertices colour green w).length+defect)
    (room : m+2*defect ≤ vertices.length) (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (u v : Fin N) (hu : u ∈ family) (hv : v ∈ family) (different : u ≠ v)
    (palette : colour u v=red ∨ colour u v=green) : colour u v=red := by
  apply force_red_pair positive vertices family distinct familyDistinct enough outside colour symmetric red green
    ?_ cycleFree u v hu hv different palette
  intro w hw z hz _
  have first := degree w hw
  have second := degree z hz
  have intersection := degree_intersection vertices colour green w z
  omega

#check force_red_pair
#print axioms force_red_pair
#check force_red_pair_from_defects
#print axioms force_red_pair_from_defects

end Erdos556External.LargeCliqueOppositeEdges
