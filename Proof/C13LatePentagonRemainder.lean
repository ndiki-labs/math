module
import all C13TerminalRemoval
import all C13BipartiteDefects

/-! Christian Hissibini, private. Recruit the second shortest odd
rim in the real exterior of a pentagon. At block orders 46 through 49
a bipartite exterior would already violate the independence cap. -/
namespace Erdos556External.C13LatePentagonRemainder

open RamseyC12 C12RimSplice C12RostaFrame C13ShortestOddRim C13RimExterior C13OddRimBudget
open C12ShortCircumference (relation)
open C13BipartiteBlock (StableCap)
open C13BipartiteDefects (side size_sum independent)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem not_bipartite {n : Nat} (G : Graph n) (r : Rim G 5) (E : Exterior G r)
    (large : 46≤n) (stable : StableCap (relation G) 20) :
    ¬(relation E.graph).Bipartite := by
  rintro ⟨part,proper⟩
  have cap (c : Bool) : (side part c).card≤20 :=
    E.stable_cap stable _ (independent (relation E.graph) part proper c)
  have total : (side part false).card+(side part true).card=n-5 := size_sum part false
  have left := cap false
  have right := cap true
  omega

abbrev eligible (n k : Nat) : Prop :=
  k=5 ∨ (k=7 ∧ 43≤n) ∨ (k=9 ∧ 44≤n) ∨ (k=11 ∧ 47≤n)

private theorem table : ∀ n k : Fin 50,43≤n.val → 5≤k.val → k.val%2=1 → k.val≠13 →
    k.val≤n.val-5 →
    C13TerminalCutNumbers.floorAt n.val-5-2*(n.val-5)≤
      2*(n.val-5)-k.val+((n.val-5)-k.val)*((n.val-5)-k.val)/4 → eligible n.val k.val := by
  decide +kernel

theorem second_rim {n : Nat} (G : Graph n) (r : Rim G 5) (E : Exterior G r)
    (lo : 43≤n) (hi : n≤49) (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (dense : C13TerminalCutNumbers.floorAt n≤G.edgeCount)
    (ledger : G.edgeCount≤5+(∑ i,E.contact i)+E.graph.edgeCount)
    (nonBipartite : ¬(relation E.graph).Bipartite) :
    ∃ k,eligible n k ∧ Nonempty (Rim E.graph k) ∧ MissingShorterOdd E.graph k := by
  obtain ⟨k,basic,odd,⟨next⟩,least⟩ := C13ActualGirth.actual_shortest_odd E.graph nonBipartite
  have large : 5≤k := by
    by_contra! tiny
    exact E.missing shorter k odd tiny (exactRim E.graph next)
  have fits : k≤n-5 := by simpa using Fintype.card_le_of_injective next.vertices next.vertices.injective
  have avoid13 := C13TerminalRemoval.lift_avoid E avoid
  have no13 : k≠13 := fun eq=>avoid13 (eq ▸ exactRim E.graph next)
  have crossing := C13TerminalRemoval.cap E (by decide) (by decide) shorter
  have max := physical E.graph next odd large least ((n-5-k)*(n-5-k)/4) (fun H missing=>
    ActualMantelCore.edge_bound H (triangle_free_of_no_three H (missing 3 (by decide) (by omega))))
  have room : C13TerminalCutNumbers.floorAt n-5-2*(n-5)≤2*(n-5)-k+(n-5-k)*(n-5-k)/4 := by omega
  exact ⟨k,table ⟨n,by omega⟩ ⟨k,by omega⟩ lo large odd no13 fits room,⟨next⟩,least⟩

set_option pp.fullNames true in
#check @second_rim
#print axioms not_bipartite
#print axioms second_rim

end Erdos556External.C13LatePentagonRemainder
