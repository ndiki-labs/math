module
import all C5BoundedTriangle
import all C5DegreeEight

/-! Christian Hissibini, private. The counter-colouring reduction
now recruits a genuine saturated dense colour of maximum degree
six or seven, with its triangle and attachment data. -/
namespace Erdos556External.C5DegreesSixSeven

open Erdos556 C12RostaFrame C5ActualColourBranches C5ArrangeMatching
open C12ShortCircumference (relation)
set_option autoImplicit false

theorem recruit (colour : Erdos556.EdgeColouring 17) (symmetric : ∀ a b,colour a b=colour b a)
    (avoid : ¬MonochromaticCycle 5 colour) :
    ∃ filled : Erdos556.EdgeColouring 17,∃ sym : ∀ a b,filled a b=filled b a,∃ c : Fin 3,
      ¬MonochromaticCycle 5 filled ∧
      let G := booleanView (RamseyC9.colourGraph filled sym c)
      46≤G.edgeCount ∧ ¬G.ContainsCycle 5 ∧ Nonempty (Rim G 3) ∧
      (∀ a b,a≠b → ¬(relation G).Adj a b → Nonempty ((relation G).SimplePath 4 a b)) ∧
      (∀ S : Finset (Fin 17),S.card=9 → ¬UniqueNeighbour (relation G) S) ∧
      (∀ v,G.degree v≤7) ∧ ∃ v,6≤G.degree v := by
  obtain ⟨filled,sym,c,noMono,dense,cycleFree,triangle,paths,noMatching,_,anchor⟩ :=
    C5BoundedTriangle.recruit colour symmetric avoid
  exact ⟨filled,sym,c,noMono,dense,cycleFree,triangle,paths,noMatching,
    C5DegreeEight.degree_cap _ cycleFree dense noMatching,anchor⟩

set_option pp.fullNames true in
#check @recruit
#print axioms recruit

end Erdos556External.C5DegreesSixSeven
