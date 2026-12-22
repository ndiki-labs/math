module
import all C13DenseRimReduced
import all C13Order43Pentagon

/-! Christian Hissibini, private. The dense nonbipartite C13 block has a
shortest triangle or a shortest pentagon at orders at least forty-four. -/
namespace Erdos556External.C13DenseRimFrom44

open RamseyC12 C12RostaFrame C13ShortestOddRim C13OddRimBudget
open C12ShortCircumference (relation)
open C13BipartiteBlock (StableCap)
open C13TerminalCutNumbers (floorAt)
set_option autoImplicit false

theorem remaining {n : Nat} (G : Graph n) (lo : 36≤n) (hi : n≤49)
    (dense : manuscriptFloor n≤G.edgeCount) (odd : ¬(relation G).Bipartite)
    (avoid : ¬G.ContainsCycle 13) (stable : StableCap (relation G) 20) :
    ∃ k, (k=3 ∨ (k=5 ∧ 44≤n)) ∧ Nonempty (Rim G k) ∧ MissingShorterOdd G k := by
  obtain ⟨k,allowed,⟨r⟩,least⟩ :=
    C13DenseRimReduced.remaining G lo hi dense odd avoid stable
  refine ⟨k,?_,⟨r⟩,least⟩
  rcases allowed with triangle|⟨pentagon,first⟩
  · exact .inl triangle
  by_cases fit : 44≤n
  · exact .inr ⟨pentagon,fit⟩
  have same : n=43 := by omega
  subst n
  subst k
  have exactFloor : floorAt 43≤manuscriptFloor 43 := by decide +kernel
  exact (C13Order43Pentagon.excludes G r least (exactFloor.trans dense) stable avoid).elim

set_option pp.fullNames true in
#check @remaining
#print axioms remaining

end Erdos556External.C13DenseRimFrom44
