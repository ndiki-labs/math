module
import all C5DegreeSixProfile
import all C5DegreeSixThreeZerosFourIsolates

/-! Verified remaining profiles for a maximum degree-six centre. -/
namespace Erdos556External.C5DegreeSixNarrowedProfile

open RamseyC12 C12ShortCircumference C5NeighbourhoodReserve
open C5NeighbourhoodBudget C5ArrangeMatching
set_option autoImplicit false

def Remaining (G : Graph 17) (v : Fin 17) : Prop :=
  let z := (zeroRows G v).card
  let i := (isolates G v).card
  (z=3 ∧ i=6) ∨ (z=4 ∧ (i=3 ∨ i=4 ∨ i=6))

theorem at_maximum (G : Graph 17) (v : Fin 17)
    (avoid : ¬ G.ContainsCycle 5) (dense : 46≤G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17), U.card=9 → ¬ UniqueNeighbour (relation G) U)
    (maxDegree : ∀ x, G.degree x≤6) (degree : G.degree v=6) :
    Remaining G v := by
  obtain ⟨three, prof⟩ | ⟨four, prof⟩ :=
    C5DegreeSixProfile.at_maximum G v avoid dense noMatching maxDegree degree
  · rcases prof with four | six
    · exact (C5DegreeSixThreeZerosFourIsolates.excluded
        G v avoid dense noMatching maxDegree degree three four).elim
    exact .inl ⟨three,six⟩
  exact .inr ⟨four,prof⟩

#print axioms at_maximum
end Erdos556External.C5DegreeSixNarrowedProfile
