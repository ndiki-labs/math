module
import all C5DegreeSixFourZerosThreeIsolates

/-! Degree six requires three zero rows and an independent shore. -/
namespace Erdos556External.C5DegreeSixLastProfile

open RamseyC12 C12ShortCircumference C5NeighbourhoodReserve
open C5NeighbourhoodBudget C5ArrangeMatching
set_option autoImplicit false

theorem at_maximum (G : Graph 17) (v : Fin 17)
    (avoid : ¬ G.ContainsCycle 5) (dense : 46≤G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17), U.card=9 → ¬UniqueNeighbour (relation G) U)
    (maxDegree : ∀ x, G.degree x≤6) (degree : G.degree v=6) :
    (zeroRows G v).card=3 ∧ (isolates G v).card=6 := by
  obtain ⟨three,six⟩ | ⟨four,three⟩ :=
    C5DegreeSixFinalProfile.at_maximum G v avoid dense noMatching maxDegree degree
  · exact ⟨three,six⟩
  exact (C5DegreeSixFourZerosThreeIsolates.excluded G v avoid dense
    noMatching maxDegree degree four three).elim

#print axioms at_maximum
end Erdos556External.C5DegreeSixLastProfile
