module
import all C13ColourAfterSevenClique
import all C13CliqueSixShortBudget

/-! Christian Hissibini, private. A hypothetical largest six-clique
in the actual dense block must have an anchored exterior return. -/
namespace Erdos556External.C13ColourSixLongFrontier

open RamseyC12 C13ColourBlockFrontier C13ColourPentagonFrontier C13CliqueRestrictedEar
open C12ShortCircumference (relation)
open C13BipartiteBlock (StableCap)
open C12RostaFrame (Rim)
set_option autoImplicit false

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) : ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 38≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 7 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      (∀ f : Fin 6 ↪ Fin B.order,(∀ i j,i≠j→G.adj (f i) (f j)=true) →
        ∃ k,6≤k ∧ Nonempty (Route G f k)) ∧
      (Nonempty (Rim G 3) ∨ (B.order=49 ∧ Nonempty (Terminal G))) := by
  obtain ⟨c,D,B,member,lower,floor,two,noCycle,stable,noSeven,shape⟩ :=
    C13ColourAfterSevenClique.reduce colour symm avoid
  refine ⟨c,D,B,member,lower,floor,two,noCycle,stable,noSeven,?_,shape⟩
  intro f clique
  by_contra absent
  exact C13CliqueSixShortBudget.excludes _ lower B.order_le floor two f clique noSeven absent

#check reduce
#print axioms reduce
end Erdos556External.C13ColourSixLongFrontier
