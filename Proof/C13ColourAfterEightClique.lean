module
import all C13ColourAfterNineClique
import all C13CliqueEightLongBudget

/-! Christian Hissibini, private. The short and long exterior return
bounds together exclude eight clique vertices in the actual dense block. -/
namespace Erdos556External.C13ColourAfterEightClique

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
      (Nonempty (Rim G 3) ∨ (B.order=49 ∧ Nonempty (Terminal G))) := by
  obtain ⟨c,D,B,member,lo,floor,two,noCycle,stable,noNine,shape⟩ :=
    C13ColourAfterNineClique.reduce colour symm avoid
  refine ⟨c,D,B,member,lo,floor,two,noCycle,stable,?_,shape⟩
  rintro ⟨f,clique⟩
  let G := booleanView ((RamseyC9.colourGraph colour symm c).induced B.vertex)
  by_cases long : ∃ k,4≤k ∧ Nonempty (Route G f k)
  · obtain ⟨M⟩ := recruit _ f long
    exact C13CliqueEightLongBudget.excludes _ lo B.order_le floor noCycle f clique noNine M
  exact C13CliqueEightShortBudget.excludes _ lo B.order_le floor two noCycle f clique noNine long

#check reduce
#print axioms reduce
end Erdos556External.C13ColourAfterEightClique
