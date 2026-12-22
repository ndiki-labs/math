module
import all C13ColourCliqueFrontier
import all C13CliqueTenLongBudget

/-! Christian Hissibini, private. In the actual block left by the
colour reduction, any ten-clique has only short routes to distinct anchors. -/
namespace Erdos556External.C13ColourTenCliqueFrontier

open C13ColourBlockFrontier C13ColourPentagonFrontier
open C12ShortCircumference (relation)
open C13BipartiteBlock (StableCap)
open C12RostaFrame (Rim)
open C13CliqueTenRowLedger (ForbidsEleven)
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
      ForbidsEleven G ∧
      (∀ f : Fin 10 ↪ Fin B.order,(∀ i j,i≠j→G.adj (f i) (f j)=true) →
        ¬∃ k,2≤k ∧ Nonempty (C13CliqueRestrictedEar.Route G f k)) ∧
      (Nonempty (Rim G 3) ∨ (B.order=49 ∧ Nonempty (Terminal G))) := by
  obtain ⟨c,D,B,member,lo,floor,two,noCycle,stable,noEleven,shape⟩ :=
    C13ColourCliqueFrontier.reduce colour symm avoid
  refine ⟨c,D,B,member,lo,floor,two,noCycle,stable,noEleven,?_,shape⟩
  intro f clique present
  exact C13CliqueTenLongBudget.excludes _ f clique noEleven lo B.order_le floor noCycle present

#check reduce
#print axioms reduce
end Erdos556External.C13ColourTenCliqueFrontier
