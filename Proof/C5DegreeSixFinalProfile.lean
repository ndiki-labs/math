module
import all C5DegreeSixFourZerosFourIsolates
import all C5DegreeSixFourZerosSixIsolates

/-! Degree-six profiles after excluding the four-zero profiles with
four and six isolated shore vertices. -/
namespace Erdos556External.C5DegreeSixFinalProfile

open RamseyC12 C12ShortCircumference C5NeighbourhoodReserve
open C5NeighbourhoodBudget C5ArrangeMatching
set_option autoImplicit false

def Remaining (G : Graph 17) (v : Fin 17) : Prop :=
  let z := (zeroRows G v).card
  let i := (isolates G v).card
  (z=3 ∧ i=6) ∨ (z=4 ∧ i=3)

theorem at_maximum (G : Graph 17) (v : Fin 17)
    (avoid : ¬ G.ContainsCycle 5) (dense : 46≤G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17), U.card=9 → ¬ UniqueNeighbour (relation G) U)
    (maxDegree : ∀ x, G.degree x≤6) (degree : G.degree v=6) :
    Remaining G v := by
  obtain ⟨three,six⟩ | ⟨four,prof⟩ :=
    C5DegreeSixNarrowedProfile.at_maximum G v avoid dense noMatching maxDegree degree
  · exact .inl ⟨three,six⟩
  rcases prof with iThree|iFour|iSix
  · exact .inr ⟨four,iThree⟩
  · exact (C5DegreeSixFourZerosFourIsolates.excluded G v avoid dense
      noMatching maxDegree degree four iFour).elim
  exact (C5DegreeSixFourZerosSixIsolates.excluded G v avoid dense
    noMatching maxDegree degree four iSix).elim

#print axioms at_maximum
end Erdos556External.C5DegreeSixFinalProfile
