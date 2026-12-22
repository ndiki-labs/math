module
import all C13GirthNineFortyFourToFortyEight
import all C13ExcludeGirthEleven

/-! Christian Hissibini, private. The verified shortest-odd-rim
reductions in the dense non-bipartite block through order 48. -/
namespace Erdos556External.C13ExcludeGirthNineThrough48

open RamseyC12 C12RostaFrame C13ShortestOddRim C13OddRimBudget
open C12ShortCircumference (relation)
open C13BipartiteBlock (StableCap)
set_option autoImplicit false

theorem excludes {n : Nat} (G : Graph n) (r : Rim G 9) (lo : 44≤n) (hi : n≤48)
    (shorter : MissingShorterOdd G 9) (avoid : ¬G.ContainsCycle 13)
    (stable : StableCap (relation G) 20) (dense : manuscriptFloor n≤G.edgeCount) : False := by
  by_cases early : n≤47
  · exact C13GirthNineEarly.excludes G r lo early shorter avoid stable dense
  have eq : n=48 := by omega
  subst n
  exact C13GirthNineFortyEight.excludes G r shorter avoid stable dense

theorem remaining_girth {n : Nat} (G : Graph n) (lo : 36≤n) (hi : n≤48)
    (dense : manuscriptFloor n≤G.edgeCount) (odd : ¬(relation G).Bipartite)
    (avoid : ¬G.ContainsCycle 13) (stable : StableCap (relation G) 20) :
    ∃ k, (k=3 ∨ k=5 ∨ k=7) ∧ C13ActualGirth.Allowed n k ∧
      Nonempty (Rim G k) ∧ MissingShorterOdd G k := by
  obtain ⟨k,space,allowed,⟨r⟩,shorter⟩ :=
    C13ExcludeGirthEleven.remaining_girth G lo (by omega) dense odd avoid stable
  refine ⟨k,?_,allowed,⟨r⟩,shorter⟩
  rcases space with h | h | h | rfl
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  unfold C13ActualGirth.Allowed at allowed
  exact (excludes G r (by omega) hi shorter avoid stable dense).elim

set_option pp.fullNames true in
#check @remaining_girth
#print axioms excludes
#print axioms remaining_girth

end Erdos556External.C13ExcludeGirthNineThrough48
