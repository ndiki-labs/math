module
import all C13DenseBlockGirth
import all C13TerminalExclusion
import all C13PentagonExclusion

/-! Christian Hissibini, private. The verified terminal estimates leave
only a triangle or a pentagon at orders 43 to 49 in the dense block. -/
namespace Erdos556External.C13DenseRimReduced

open RamseyC12 C12RostaFrame C13ShortestOddRim C13OddRimBudget
open C12ShortCircumference (relation)
open C13BipartiteBlock (StableCap)
set_option autoImplicit false

theorem remaining {n : Nat} (G : Graph n) (lo : 36≤n) (hi : n≤49)
    (dense : manuscriptFloor n≤G.edgeCount) (odd : ¬(relation G).Bipartite)
    (avoid : ¬G.ContainsCycle 13) (stable : StableCap (relation G) 20) :
    ∃ k, (k=3 ∨ (k=5 ∧ 43≤n)) ∧ Nonempty (Rim G k) ∧ MissingShorterOdd G k := by
  obtain ⟨k,branch,allowed,⟨r⟩,shorter⟩ := C13DenseBlockGirth.remaining G lo hi dense odd avoid stable
  refine ⟨k,?_,⟨r⟩,shorter⟩
  rcases branch with h|h|h
  · exact .inl h
  · subst k
    have first : 37≤n := by
      rcases allowed with c|⟨_,c⟩|⟨c,_⟩|⟨c,_⟩|⟨c,_⟩ <;> omega
    by_cases large : 43≤n
    · exact .inr ⟨rfl,large⟩
    exfalso
    by_cases early : n≤40
    · exact C13TerminalExclusion.excludes G r (.inl ⟨rfl,first,early⟩) shorter dense stable avoid
    exact C13PentagonExclusion.excludes G r (by omega) shorter dense stable avoid
  subst k
  have first : 41≤n := by
    rcases allowed with c|⟨c,_⟩|⟨_,c⟩|⟨c,_⟩|⟨c,_⟩ <;> omega
  exact (C13TerminalExclusion.excludes G r (.inr ⟨rfl,first,hi⟩) shorter dense stable avoid).elim

set_option pp.fullNames true in
#check @remaining
#print axioms remaining

end Erdos556External.C13DenseRimReduced
