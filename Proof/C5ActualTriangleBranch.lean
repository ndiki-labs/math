module
import all C5SevenRimGraphCandidate
import all C5SevenRimVerifiedProfiles

/-! Christian Hissibini, private. The verified dense-colour
reduction leaves a genuine triplet of vertices forming a triangle. -/
namespace Erdos556External.C5ActualTriangleBranch

open Erdos556
open C12RostaFrame
open C12ShortCircumference (relation)
open C5ActualColourBranches
set_option autoImplicit false

theorem recruit (colour : EdgeColouring 17) (symmetric : ∀ a b,colour a b=colour b a)
    (avoid : ¬MonochromaticCycle 5 colour) :
    ∃ filled : EdgeColouring 17,∃ sym : ∀ a b,filled a b=filled b a,∃ c : Fin 3,
      ¬MonochromaticCycle 5 filled ∧
      let G := booleanView (RamseyC9.colourGraph filled sym c)
      46≤G.edgeCount ∧ ¬G.ContainsCycle 5 ∧ Nonempty (Rim G 3) := by
  obtain ⟨filled,sym,c,noMono,dense,cycleFree,branches⟩ :=
    C5ActualColourBranches.recruit colour symmetric avoid
  let H := RamseyC9.colourGraph filled sym c
  let G := booleanView H
  refine ⟨filled,sym,c,noMono,dense,cycleFree,?_⟩
  rcases branches with triangle | seven
  · exact triangle
  obtain ⟨r,E,part,shorter,_,total,proper,sizes⟩ := seven
  have noMatching (S : Finset (Fin 17)) (size : S.card=9) :
      ¬C5ArrangeMatching.UniqueNeighbour (relation G) S := by
    intro links
    apply C5NoNineMatchingInColour.excludes filled sym noMono c S size
    intro x hx y hy z hz xy xz
    exact links x hx y hy z hz ((adj_view H x y).mpr xy) ((adj_view H x z).mpr xz)
  have budgets : C5SevenRimRoot.AllBudgets := by
    intro a lo hi A B hA hB massA massB enough
    have sizes : a=3 ∨ a=4 ∨ a=5 := by omega
    rcases sizes with rfl | rfl | rfl
    · exact C5SevenRimVerifiedProfiles.from3 A B hA hB massA massB enough
    · exact C5SevenRimVerifiedProfiles.from4 A B hA hB massA massB enough
    · exact C5SevenRimVerifiedProfiles.from5 A B hA hB massA massB enough
  exact False.elim (C5SevenRimRoot.excludes budgets G r E shorter dense total part proper sizes noMatching)

set_option pp.fullNames true in
#check @recruit
#print axioms recruit

end Erdos556External.C5ActualTriangleBranch
