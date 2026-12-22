module
import all C13ColourPentagonFrontier
import all C13CliqueElevenBudget

/-! Christian Hissibini, private. Consume the large-clique exclusion
on the actual block left by the C13 colour reduction. -/
namespace Erdos556External.C13ColourCliqueFrontier

open C13ColourBlockFrontier C13ColourPentagonFrontier
open C12ShortCircumference (relation)
open C13BipartiteBlock (StableCap)
open C12RostaFrame (Rim)
set_option autoImplicit false

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) :
    ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 38≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 11 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      (Nonempty (Rim G 3) ∨ (B.order=49 ∧ Nonempty (Terminal G))) := by
  obtain ⟨c,D,B,member,lo,floor,two,noCycle,stable,shape⟩ :=
    C13ColourPentagonFrontier.reduce colour symm avoid
  refine ⟨c,D,B,member,lo,floor,two,noCycle,stable,?_,shape⟩
  rintro ⟨f,clique⟩
  exact C13CliqueElevenBudget.excludes _ lo B.order_le floor two stable noCycle f clique

#check reduce
#print axioms reduce
end Erdos556External.C13ColourCliqueFrontier
