module
import all C13SinglePentagon45
import all C13LatePentagonRemainder

/-! Christian Hissibini, private. At every remaining block order on the
pentagon branch, the actual exterior contains a second shortest odd rim. -/
namespace Erdos556External.C13SecondOddRim

open RamseyC12 C12RostaFrame C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation)
open C13TerminalCutNumbers (floorAt)
open C13BipartiteBlock (StableCap)
open scoped BigOperators
set_option autoImplicit false

theorem exterior_nonbipartite {n : Nat} (G : Graph n) (r : Rim G 5) (E : Exterior G r)
    (lo : 43≤n) (shorter : MissingShorterOdd G 5) (dense : floorAt n≤G.edgeCount)
    (stable : StableCap (relation G) 20) (avoid : ¬G.ContainsCycle 13)
    (ledger : G.edgeCount≤5+(∑ i,E.contact i)+E.graph.edgeCount) :
    ¬(relation E.graph).Bipartite := by
  by_cases small : n≤44
  · exact C13SinglePentagonBipartite.excludes_order43_or44 G r E lo small shorter dense stable avoid ledger
  by_cases middle : n=45
  · subst n
    exact C13SinglePentagon45.closes G r E shorter dense stable avoid ledger
  exact C13LatePentagonRemainder.not_bipartite G r E (by omega) stable

theorem recruit {n : Nat} (G : Graph n) (r : Rim G 5)
    (lo : 43≤n) (hi : n≤49)
    (shorter : MissingShorterOdd G 5) (dense : floorAt n≤G.edgeCount)
    (stable : StableCap (relation G) 20) (avoid : ¬G.ContainsCycle 13) :
    ∃ E : Exterior G r,∃ k,C13LatePentagonRemainder.eligible n k ∧
      Nonempty (Rim E.graph k) ∧ MissingShorterOdd E.graph k := by
  obtain ⟨E,ledger⟩ := exists_exterior G r (by decide) shorter
  have nonbip := exterior_nonbipartite G r E lo shorter dense stable avoid ledger
  obtain ⟨k,fits,rim,least⟩ := C13LatePentagonRemainder.second_rim G r E lo hi shorter avoid dense ledger nonbip
  exact ⟨E,k,fits,rim,least⟩

set_option pp.fullNames true in
#check @recruit
#print axioms exterior_nonbipartite
#print axioms recruit

end Erdos556External.C13SecondOddRim
