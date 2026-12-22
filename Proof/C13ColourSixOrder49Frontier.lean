module
import all C13SixThirtyExcluded
import all C13ColourSixLowMarksFrontier

/-! Christian Hissibini, private. A six-clique in the real dense
block now forces order 49 and a shortest eleven-edge return. -/
namespace Erdos556External.C13ColourSixOrder49Frontier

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
      (∀ (f : Fin 6 ↪ Fin B.order) (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true),
        B.order=49 ∧ ∃ M : Shortest G f 6,M.length=11) ∧
      (Nonempty (Rim G 3) ∨ (B.order=49 ∧ Nonempty (Terminal G))) := by
  obtain ⟨c,D,B,member,lower,floor,two,noCycle,stable,noSeven,returns,shape⟩ :=
    C13ColourSixLowMarksFrontier.reduce colour symm avoid
  refine ⟨c,D,B,member,lower,floor,two,noCycle,stable,noSeven,?_,shape⟩
  intro f clique
  obtain ⟨room,M,lo,hi,marks⟩ := returns f clique
  have brief : M.length≤12 := hi.trans (Nat.sub_le_sub_right B.order_le 37)
  have shorter : M.length≠B.order-37 := by
    intro full
    have size : B.order=M.length+37 := by
      rw [full,Nat.sub_add_cancel ((by decide : 37≤48).trans room)]
    exact C13SixThirtyExcluded.excludes _ floor noCycle f clique noSeven M brief size (marks full)
  clear marks
  have upper := B.order_le
  exact ⟨by omega, M, by omega⟩

#check reduce
#print axioms reduce
end Erdos556External.C13ColourSixOrder49Frontier
