module
import all C13ColourOrder48To49BoundaryProfiles
import all C13Order49MixedActual

/-! The terminal profile of the actual order-49 colour block has either
two pentagons or one heptagon with one, two or three pentagons. -/
namespace Erdos556External.C13ColourOrder49MixedFrontier

open RamseyC12
open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13ColourBlockFrontier (booleanView)
open C13BipartiteBlock (StableCap)
open C13ColourAfterOrder49Defects (TerminalProfiles)
open C13BipartiteDefects (side)
open C12ShortCircumference (relation)
set_option autoImplicit false
set_option maxHeartbeats 0

structure ResidualTerminal {n : Nat} (G : Graph n) where
  terminal : TerminalProfiles G
  shape : let W := terminal.terminal.witness.witness.witness
    W.frame.removed=[5,5] ∨
    C13Order49MixedProfiles.Residue W.frame (side W.part W.c).card
      ((side W.part W.c).card*(side W.part (!W.c)).card-(G.induced W.label W.label.injective).edgeCount)

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) : ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 48≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 6 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      ((∃ T : Triangular G,Nonempty (Survives T) ∧
        (B.order=48→(T.a=0→T.route.length≤16) ∧
          (T.a=1→T.route.length≤16) ∧ (T.a=2→T.route.length≤17)) ∧
        (B.order=49→(T.a=1→T.route.length≤18) ∧ (T.a=2→T.route.length≤19))) ∨
        (B.order=49 ∧ Nonempty (ResidualTerminal G))) := by
  obtain ⟨c,D,B,member,lower,floor,two,noCycle,noStable,noSix,paths⟩ :=
    C13ColourOrder48To49BoundaryProfiles.reduce colour symm avoid
  refine ⟨c,D,B,member,lower,floor,two,noCycle,noStable,noSix,?_⟩
  rcases paths with triangle|⟨order,⟨T⟩⟩
  · exact .inl triangle
  have bound : C13OddRimBudget.manuscriptFloor B.order=392 := by rw [order];decide
  exact .inr ⟨order,⟨⟨T,C13Order49MixedActual.restrict T order (bound ▸ floor) noCycle⟩⟩⟩

#print axioms reduce
end Erdos556External.C13ColourOrder49MixedFrontier
