module
import all C13ColourSixLongFrontier
import all C13CliqueSixLongBudget

/-! Christian Hissibini, private. A six-clique now forces the actual
dense block to order at least 46 and its shortest return to length 11 through 14. -/
namespace Erdos556External.C13ColourSixShortenedFrontier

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
        46≤B.order ∧ ∃ M : Shortest G f 6,11≤M.length ∧ M.length≤14) ∧
      (Nonempty (Rim G 3) ∨ (B.order=49 ∧ Nonempty (Terminal G))) := by
  obtain ⟨c,D,B,member,lower,floor,two,noCycle,stable,noSeven,returns,shape⟩ :=
    C13ColourSixLongFrontier.reduce colour symm avoid
  refine ⟨c,D,B,member,lower,floor,two,noCycle,stable,noSeven,?_,shape⟩
  intro f clique
  obtain ⟨M⟩ := recruit _ f (returns f clique)
  obtain ⟨large,lo,hi⟩ := C13CliqueSixLongBudget.restrict _ lower B.order_le floor noCycle f clique noSeven M
  exact ⟨large,M,lo,hi⟩

#check reduce
#print axioms reduce
end Erdos556External.C13ColourSixShortenedFrontier
