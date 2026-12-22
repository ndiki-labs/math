module
import all C13Order49ThreePentagons
import all C13ColourAfterOrder40

/-! Christian Hissibini, private. Remove the three-pentagon terminal case
from the actual colouring reduction at order 49. -/
namespace Erdos556External.C13ColourAfterThreePentagons

open Erdos556 RamseyC12 C13ColourBlockFrontier
open C12ShortCircumference (relation)
open C13BipartiteBlock (StableCap)
open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13ColourPentagonFrontier (Terminal)
open C13TerminalChain (Chain)
open C13ShortestOddRim (MissingShorterOdd)
set_option autoImplicit false

private theorem noShorter {n m : Nat} {G : Graph n} {F : Fin m ↪ Fin n}
    (chain : Chain G m F [5,5,5]) : MissingShorterOdd G 5 := by
  cases chain
  assumption

private theorem excludes {n : Nat} (G : Graph n) (size : n=49) (T : Terminal G)
    (avoid : ¬G.ContainsCycle 13) (dense : 392≤G.edgeCount) :
    T.frame.removed≠[5,5,5] := by
  subst n
  intro eq
  have chain : Chain G T.frame.left T.label [5,5,5] := eq ▸ T.chain
  exact C13Order49ThreePentagons.excludes G T.label chain (noShorter chain) avoid dense
    T.part T.c T.proper T.sorted T.largest

structure TerminalAfterThree {n : Nat} (G : Graph n) where
  witness : Terminal G
  excludeThreePentagons : witness.frame.removed≠[5,5,5]

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) : ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 41≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 6 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      ((∃ T : Triangular G,Nonempty (Survives T)) ∨
        (B.order=49 ∧ Nonempty (TerminalAfterThree G))) := by
  obtain ⟨c,D,B,member,large,floor,two,noCycle,noStable,noSix,shape⟩ :=
    C13ColourAfterOrder40.reduce colour symm avoid
  refine ⟨c,D,B,member,large,floor,two,noCycle,noStable,noSix,?_⟩
  rcases shape with triangle|⟨nEq,⟨T⟩⟩
  · exact Or.inl triangle
  have eq : C13OddRimBudget.manuscriptFloor B.order=392 := by rw [nEq];decide
  exact Or.inr ⟨nEq,⟨⟨T,excludes _ nEq T noCycle (eq ▸ floor)⟩⟩⟩

#print axioms reduce
end Erdos556External.C13ColourAfterThreePentagons

