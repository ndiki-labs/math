module
import all C13Order49OneHeptagon

/-! Two pentagons are the only terminal sequence left in the actual
order-49 triangle-free colour block. -/
namespace Erdos556External.C13ColourOrder49PureTwoFrontier

open RamseyC12 C12RostaRed C13ShortestOddRim
open C13TerminalChain
open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13ColourBlockFrontier (booleanView)
open C13BipartiteBlock (StableCap)
open C13ColourAfterOrder49Defects (TerminalProfiles)
open C13ColourOrder49OneHeptagonFrontier (OneHeptagonTerminal)
open C13BipartiteDefects (side)
open C12ShortCircumference (relation)
set_option autoImplicit false
set_option maxHeartbeats 0

structure TwoPentagonsTerminal {n : Nat} (G : Graph n) where
  terminal : TerminalProfiles G
  sequence : terminal.terminal.witness.witness.witness.frame.removed=[5,5]

private theorem initial_short {n m : Nat} {G : Graph n} {L : Fin m ↪ Fin n} {suffix : List Nat}
    (chain : Chain G m L (5::suffix)) : MissingShorterOdd G 5 := by
  cases chain
  assumption

private theorem restrict {n : Nat} {G : Graph n} (T : OneHeptagonTerminal G)
    (order : n=49) (dense : 392≤G.edgeCount) (avoid : ¬G.ContainsCycle 13)
    (stable : StableCap (relation G) 20) : Nonempty (TwoPentagonsTerminal G) := by
  subst n
  let W := T.terminal.terminal.terminal.witness.witness.witness
  rcases T.shape with pure|⟨mixed,limits⟩
  · exact ⟨⟨T.terminal.terminal,pure⟩⟩
  have chain : Chain G W.frame.left W.label [5,7] := mixed ▸ W.chain
  exact (C13Order49OneHeptagon.excludes G W.label chain (initial_short chain) stable dense avoid
    W.part W.c W.proper limits).elim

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
        (B.order=49 ∧ Nonempty (TwoPentagonsTerminal G))) := by
  obtain ⟨c,D,B,member,lower,floor,two,noCycle,noStable,noSix,paths⟩ :=
    C13ColourOrder49OneHeptagonFrontier.reduce colour symm avoid
  refine ⟨c,D,B,member,lower,floor,two,noCycle,noStable,noSix,?_⟩
  rcases paths with triangle|⟨order,⟨T⟩⟩
  · exact .inl triangle
  have bound : C13OddRimBudget.manuscriptFloor B.order=392 := by rw [order];decide
  exact .inr ⟨order,restrict T order (bound ▸ floor) noCycle noStable⟩

#print axioms reduce
end Erdos556External.C13ColourOrder49PureTwoFrontier
