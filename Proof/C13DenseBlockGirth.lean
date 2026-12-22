module
import all C13GirthNineSpanningCandidate
import all C13ExcludeGirthNineThrough48

/-! Christian Hissibini, private. On the complete dense-block range of
C13, the only remaining shortest odd cycles have length 3, 5, or 7. -/
namespace Erdos556External.C13DenseBlockGirth

open RamseyC12 C12RostaFrame C13ShortestOddRim C13OddRimBudget
open C12ShortCircumference (relation)
open C13BipartiteBlock (StableCap)
set_option autoImplicit false

theorem remaining {n : Nat} (G : Graph n) (lo : 36≤n) (hi : n≤49)
    (dense : manuscriptFloor n≤G.edgeCount) (odd : ¬(relation G).Bipartite)
    (avoid : ¬G.ContainsCycle 13) (stable : StableCap (relation G) 20) :
    ∃ k, (k=3 ∨ k=5 ∨ k=7) ∧ C13ActualGirth.Allowed n k ∧
      Nonempty (Rim G k) ∧ MissingShorterOdd G k := by
  by_cases early : n≤48
  · exact C13ExcludeGirthNineThrough48.remaining_girth G lo early dense odd avoid stable
  have last : n=49 := by omega
  subst n
  obtain ⟨k,range,allowed,⟨r⟩,shorter⟩ :=
    C13ExcludeGirthEleven.remaining_girth G (by decide) (by decide) dense odd avoid stable
  refine ⟨k,?_,allowed,⟨r⟩,shorter⟩
  rcases range with exact3 | exact5 | exact7 | rfl
  · exact .inl exact3
  · exact .inr (.inl exact5)
  · exact .inr (.inr exact7)
  have final : 392≤G.edgeCount := dense
  exact (C13GirthNineFortyNine.excludes G r shorter avoid stable final).elim

set_option pp.fullNames true in
#check @remaining
#print axioms remaining

end Erdos556External.C13DenseBlockGirth
