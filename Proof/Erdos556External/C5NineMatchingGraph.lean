module
import all Erdos556External.C5MatchingReduction
import all Erdos556External.C5NineMatchingProof

/-! Christian Hissibini, private. Discharge the nine-vertex premise in
the saturated-colour reduction on the actual complete graph of order 17. -/
namespace Erdos556External.C5NineMatchingGraph

open Erdos556
open RamseyC9 (colourGraph)
set_option autoImplicit false

theorem recruit (colour : EdgeColouring 17) (sym : ∀ a b, colour a b=colour b a)
    (cycleFree : ¬MonochromaticCycle 5 colour) :
    ∃ filled : EdgeColouring 17, ∃ symmetric : ∀ a b, filled a b=filled b a,
      ∃ c : Fin 3, ¬MonochromaticCycle 5 filled ∧
        46≤(colourGraph filled symmetric c).edgeCount ∧
        (∀ a b, a≠b → ¬(colourGraph filled symmetric c).Adj a b →
          Nonempty ((colourGraph filled symmetric c).SimplePath 4 a b)) ∧
        ¬∃ part : Fin 17 → Bool, ∀ a b, (colourGraph filled symmetric c).Adj a b →
          part a≠part b :=
  C5MatchingReduction.recruit_nonbipartite C5NineMatchingProof.two_colour_bound sym cycleFree

#print axioms recruit

end Erdos556External.C5NineMatchingGraph
