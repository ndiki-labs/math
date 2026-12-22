module
import all C13SmallCliqueCoreDebits

/-! Christian Hissibini, private. Supply the real cut and the return
constraints on its attachment rows in the triangular colour branch. -/
namespace Erdos556External.C13ColourSmallCliqueCoreFrontier

open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliqueCoreDebits (Debits)
open C13ColourBlockFrontier (booleanView)
open C13BipartiteBlock (StableCap)
open C13ColourPentagonFrontier (Terminal)
open C12ShortCircumference (relation)
set_option autoImplicit false

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) : ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 38≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 6 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      ((∃ T : Triangular G,T.route.length≤22 ∧ Nonempty (Debits T)) ∨
        (B.order=49 ∧ Nonempty (Terminal G))) := by
  obtain ⟨c,D,B,member,lower,floor,two,noCycle,stable,noSix,shape⟩ :=
    C13ColourSmallCliqueBoundedReturns.reduce colour symm avoid
  refine ⟨c,D,B,member,lower,floor,two,noCycle,stable,noSix,?_⟩
  rcases shape with ⟨T,brief⟩|pentagons
  · exact Or.inl ⟨T,brief,C13SmallCliqueCoreDebits.paid T brief noCycle⟩
  exact Or.inr pentagons

#print axioms reduce
end Erdos556External.C13ColourSmallCliqueCoreFrontier
