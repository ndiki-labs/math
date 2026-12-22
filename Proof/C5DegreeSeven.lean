module
import all C5DegreesSixSeven
import all C5DegreeSevenSingletonZero
import all C5DegreeSevenTwoZeros
import all C5DegreeSevenThreeZeros

namespace Erdos556External.C5DegreeSeven

open RamseyC12 C12RostaFrame C12ShortCircumference C5ArrangeMatching C5ActualColourBranches
open C5NeighbourhoodBudget
set_option autoImplicit false

theorem excluded (G : Graph 17) (v : Fin 17) (avoid : ¬ G.ContainsCycle 5)
    (dense : 46 ≤ G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17), U.card = 9 → ¬ UniqueNeighbour (relation G) U)
    (maxDegree : ∀ x, G.degree x ≤ 7) (degree : G.degree v = 7) : False := by
  have lower := C5DegreeSevenSingletonZero.two_zero_rows G v avoid dense noMatching maxDegree
    (degree ▸ (by decide : 6 ≤ 7))
  have upper := C5DegreeSevenTripleReserve.fewer_than_five G v avoid dense noMatching degree
  have sizes : (zeroRows G v).card = 2 ∨ (zeroRows G v).card = 3 ∨ (zeroRows G v).card = 4 := by omega
  rcases sizes with two | three | four
  · exact C5DegreeSevenTwoZeros.excluded G v avoid dense noMatching degree two
  · exact C5DegreeSevenThreeZeros.excluded G v avoid dense noMatching degree three
  · exact C5DegreeSevenFourZeros.excluded G v avoid dense noMatching degree four

theorem degree_cap (G : Graph 17) (avoid : ¬ G.ContainsCycle 5) (dense : 46 ≤ G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17), U.card = 9 → ¬ UniqueNeighbour (relation G) U)
    (maxDegree : ∀ x, G.degree x ≤ 7) (v : Fin 17) : G.degree v ≤ 6 := by
  by_contra! above
  have cap := maxDegree v
  exact excluded G v avoid dense noMatching maxDegree (by omega)

theorem recruit (colour : Erdos556.EdgeColouring 17) (symmetric : ∀ a b, colour a b = colour b a)
    (avoid : ¬ Erdos556.MonochromaticCycle 5 colour) :
    ∃ filled : Erdos556.EdgeColouring 17, ∃ sym : ∀ a b, filled a b = filled b a, ∃ c : Fin 3,
      ¬ Erdos556.MonochromaticCycle 5 filled ∧
      let G := booleanView (RamseyC9.colourGraph filled sym c)
      46 ≤ G.edgeCount ∧ ¬ G.ContainsCycle 5 ∧ Nonempty (Rim G 3) ∧
      (∀ a b, a ≠ b → ¬ (relation G).Adj a b → Nonempty ((relation G).SimplePath 4 a b)) ∧
      (∀ S : Finset (Fin 17), S.card = 9 → ¬ UniqueNeighbour (relation G) S) ∧
      (∀ v, G.degree v ≤ 6) ∧ ∃ v, G.degree v = 6 := by
  obtain ⟨filled,sym,c,noMono,dense,cycleFree,tri,paths,noMatching,cap,vertex,lo⟩ :=
    C5DegreesSixSeven.recruit colour symmetric avoid
  have lowerCap := degree_cap _ cycleFree dense noMatching cap
  exact ⟨filled,sym,c,noMono,dense,cycleFree,tri,paths,noMatching,lowerCap,
    vertex,Nat.le_antisymm (lowerCap vertex) lo⟩

end Erdos556External.C5DegreeSeven

#print axioms Erdos556External.C5DegreeSeven.excluded
#print axioms Erdos556External.C5DegreeSeven.recruit
