module
import all C13Order44Pentagon

/-! Christian Hissibini, private. The dense nonbipartite C13 block has a
shortest triangle or a shortest pentagon at orders at least forty-five. -/
namespace Erdos556External.C13DenseRimFrom45

open RamseyC12 C12RostaFrame C13ShortestOddRim C13OddRimBudget
open C12ShortCircumference (relation)
open C13BipartiteBlock (StableCap)
open C13TerminalCutNumbers (floorAt)
set_option autoImplicit false

theorem remaining {n : Nat} (G : Graph n) (lo : 36≤n) (hi : n≤49)
    (dense : manuscriptFloor n≤G.edgeCount) (odd : ¬(relation G).Bipartite)
    (avoid : ¬G.ContainsCycle 13) (stable : StableCap (relation G) 20) :
    ∃ k, (k=3 ∨ (k=5 ∧ 45≤n)) ∧ Nonempty (Rim G k) ∧ MissingShorterOdd G k := by
  obtain ⟨k,allowed,⟨r⟩,least⟩ :=
    C13DenseRimFrom44.remaining G lo hi dense odd avoid stable
  refine ⟨k,?_,⟨r⟩,least⟩
  rcases allowed with triangle|⟨pentagon,first⟩
  · exact .inl triangle
  by_cases fit : 45≤n
  · exact .inr ⟨pentagon,fit⟩
  have same : n=44 := by omega
  subst n
  subst k
  have exactFloor : floorAt 44≤manuscriptFloor 44 := by decide +kernel
  exact (C13Order44Pentagon.excludes G r least (exactFloor.trans dense) stable avoid).elim

set_option pp.fullNames true in
#check @remaining
#print axioms remaining

end Erdos556External.C13DenseRimFrom45
