module
import all C13SixLaterFrontierBudget
import all C13ColourSixOrder48Frontier

/-! Christian Hissibini, private. In the real block a six-clique
requires an eleven-edge return at order 48 or an eleven- or
twelve-edge return at order 49. The smaller possible exterior
has at least three vertices with multiple clique attachments. -/
namespace Erdos556External.C13ColourSixExteriorFrontier

open RamseyC12 C12CliqueExteriorPaths C13ColourBlockFrontier C13ColourPentagonFrontier C13CliqueRestrictedEar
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
        48≤B.order ∧ ∃ M : Shortest G f 6,11≤M.length ∧ M.length≤B.order-37 ∧
          (M.length=B.order-37→
            3≤(C13CliqueSixLongBudget.marked G f ((C13CliqueNineShortBudget.cliqueSet f)ᶜ\C13CliqueSixLongRows.pathSet M)).card)) ∧
      (Nonempty (Rim G 3) ∨ (B.order=49 ∧ Nonempty (Terminal G))) := by
  obtain ⟨c,D,B,member,lower,floor,two,noCycle,stable,noSeven,returns,shape⟩ :=
    C13ColourSixOrder48Frontier.reduce colour symm avoid
  refine ⟨c,D,B,member,lower,floor,two,noCycle,stable,noSeven,?_,shape⟩
  intro f clique
  obtain ⟨room,M,lo,hi⟩ := returns f clique
  have ⟨len,marks⟩ := C13SixLaterFrontierBudget.exterior _ room B.order_le floor noCycle f clique noSeven M hi
  exact ⟨room,M,lo,len,marks⟩

#check reduce
#print axioms reduce
end Erdos556External.C13ColourSixExteriorFrontier
