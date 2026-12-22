module
import all C13SixOrder47Budget
import all C13ColourSixCoupledFrontier

/-! Christian Hissibini, private. A six-clique now forces the actual
dense block to order at least 48 and its shortest return to length 11 through 13. -/
namespace Erdos556External.C13ColourSixOrder48Frontier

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
        48≤B.order ∧ ∃ M : Shortest G f 6,11≤M.length ∧ M.length≤13) ∧
      (Nonempty (Rim G 3) ∨ (B.order=49 ∧ Nonempty (Terminal G))) := by
  obtain ⟨c,D,B,member,lower,floor,two,noCycle,stable,noSeven,returns,shape⟩ :=
    C13ColourSixCoupledFrontier.reduce colour symm avoid
  refine ⟨c,D,B,member,lower,floor,two,noCycle,stable,noSeven,?_,shape⟩
  intro f clique
  obtain ⟨room,M,lo,hi⟩ := returns f clique
  refine ⟨?_,M,lo,hi⟩
  by_contra! low
  exact C13SixOrder47Budget.excludes _ (by omega) floor noCycle f clique noSeven M hi

#check reduce
#print axioms reduce
end Erdos556External.C13ColourSixOrder48Frontier
