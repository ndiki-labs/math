module
import all C5DegreeSixFiveZeros
import all C5DegreeSixThreeZeros
import all C5DegreeSixFourZeros

/-! The remaining shore profiles of a degree-six centre in the dense
pentagon-free colour. -/
namespace Erdos556External.C5DegreeSixProfile

open RamseyC12 C12ShortCircumference C5NeighbourhoodReserve
open C5NeighbourhoodBudget C5ArrangeMatching
set_option autoImplicit false

def Remaining (G : Graph 17) (v : Fin 17) : Prop :=
  let z := (zeroRows G v).card
  let i := (isolates G v).card
  (z=3 ∧ (i=4 ∨ i=6)) ∨ (z=4 ∧ (i=3 ∨ i=4 ∨ i=6))

theorem at_maximum (G : Graph 17) (v : Fin 17)
    (avoid : ¬ G.ContainsCycle 5) (dense : 46≤G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17), U.card=9 → ¬ UniqueNeighbour (relation G) U)
    (maxDegree : ∀ x, G.degree x≤6) (degree : G.degree v=6) :
    Remaining G v := by
  rcases C5DegreeSixFiveZeros.only_three_or_four G v avoid dense noMatching maxDegree degree
    with three|four
  · exact .inl ⟨three,C5DegreeSixThreeZeros.profile G v avoid dense noMatching maxDegree degree three⟩
  exact .inr ⟨four,C5DegreeSixFourZeros.profile G v avoid dense noMatching maxDegree degree four⟩

#print axioms at_maximum
end Erdos556External.C5DegreeSixProfile
