module
public meta import Lean.PrivateName
import all C13ColourAfterThreePentagons
import all C13ColourAfterOrder41

/-! Christian Hissibini, private. Apply both discharged branches to the
same actual dense block of the original 3-colouring. -/
namespace Erdos556External.C13ColourAfterOrder41AndThree

open Erdos556 RamseyC12 C13ColourBlockFrontier
open C12ShortCircumference (relation)
open C13BipartiteBlock (StableCap)
open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13ColourAfterThreePentagons (TerminalAfterThree)
set_option autoImplicit false

macro "order41Block%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13ColourAfterOrder41 name.getId))

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) : ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 42≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 6 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      ((∃ T : Triangular G,Nonempty (Survives T)) ∨
        (B.order=49 ∧ Nonempty (TerminalAfterThree G))) := by
  obtain ⟨c,D,B,member,lo,floor,two,noCycle,noStable,noSix,shape⟩ :=
    C13ColourAfterThreePentagons.reduce colour symm avoid
  refine ⟨c,D,B,member,?_,floor,two,noCycle,noStable,noSix,shape⟩
  by_contra! short
  have exactly : B.order=41 := by omega
  rcases shape with ⟨T,⟨S⟩⟩|⟨order,_⟩
  · exact (order41Block% Erdos556External.C13ColourAfterOrder41.cannot) exactly S floor noCycle noStable noSix
  omega

#print axioms reduce
end Erdos556External.C13ColourAfterOrder41AndThree

