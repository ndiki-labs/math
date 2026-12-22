module
import all C13ColourAfterEightClique
import all C13CliqueSevenShortBudget

/-! Christian Hissibini, private. Every seven-clique in the actual dense block has a long exterior return. -/
namespace Erdos556External.C13ColourSevenLongFrontier

open RamseyC12 C13CliqueRestrictedEar
open C13ColourBlockFrontier C13ColourPentagonFrontier
open C12ShortCircumference (relation)
open C13BipartiteBlock (StableCap)
open C12RostaFrame (Rim)
set_option autoImplicit false
set_option maxRecDepth 16384

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) :
    ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 38≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 8 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      (∀ f : Fin 7 ↪ Fin B.order,(∀ i j,i≠j→G.adj (f i) (f j)=true) →
        ∃ k,5≤k ∧ Nonempty (Route G f k)) ∧
      (Nonempty (Rim G 3) ∨ (B.order=49 ∧ Nonempty (Terminal G))) := by
  obtain ⟨c,D,B,member,lo,floor,two,noCycle,stable,noEight,shape⟩ :=
    C13ColourAfterEightClique.reduce colour symm avoid
  refine ⟨c,D,B,member,lo,floor,two,noCycle,stable,noEight,?_,shape⟩
  intro f clique
  by_contra noLong
  exact C13CliqueSevenShortBudget.excludes _ lo B.order_le floor two noCycle f clique noEight noLong

#check reduce
#print axioms reduce
end Erdos556External.C13ColourSevenLongFrontier
