module
import all C13Order49TwoThreePentagonsAndHeptagon

/-! The actual order-49 terminal branch has either two pentagons or
one pentagon and one heptagon. -/
namespace Erdos556External.C13ColourOrder49OneHeptagonFrontier

open RamseyC12
open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13ColourBlockFrontier (booleanView)
open C13BipartiteBlock (StableCap)
open C13ColourOrder49MixedFrontier (ResidualTerminal)
open C13TerminalChain C12RostaRed C13ShortestOddRim
open C13BipartiteDefects (side)
open C12ShortCircumference (relation)
set_option autoImplicit false
set_option maxHeartbeats 0

structure OneHeptagonTerminal {n : Nat} (G : Graph n) where
  terminal : ResidualTerminal G
  shape : let W := terminal.terminal.terminal.witness.witness.witness
    let a := (side W.part W.c).card
    let b := (side W.part (!W.c)).card
    let d := a*b-(G.induced W.label W.label.injective).edgeCount
    W.frame.removed=[5,5] ∨ (W.frame.removed=[5,7] ∧ (a=17 ∧ d≤102 ∨ a=18 ∧ d≤106))

private theorem initial_short {n m : Nat} {G : Graph n} {L : Fin m ↪ Fin n} {suffix : List Nat}
    (chain : Chain G m L (5::suffix)) : MissingShorterOdd G 5 := by
  cases chain
  assumption

private theorem restrict {n : Nat} {G : Graph n} (T : ResidualTerminal G)
    (order : n=49) (dense : 392≤G.edgeCount) (avoid : ¬G.ContainsCycle 13) :
    Nonempty (OneHeptagonTerminal G) := by
  subst n
  let W := T.terminal.terminal.witness.witness.witness
  refine ⟨⟨T,?_⟩⟩
  rcases T.shape with pure|one|two|three
  · exact .inl pure
  · exact .inr one
  · exfalso
    have chain : Chain G W.frame.left W.label [5,5,7] := two.1 ▸ W.chain
    have short := initial_short chain
    exact C13Order49TwoThreePentagonsAndHeptagon.excludes (p:=2)
      G W.label chain short dense avoid W.part W.c W.proper (.inl ⟨rfl,two.2⟩)
  exfalso
  have chain : Chain G W.frame.left W.label [5,5,5,7] := three.1 ▸ W.chain
  have short := initial_short chain
  exact C13Order49TwoThreePentagonsAndHeptagon.excludes (p:=3)
    G W.label chain short dense avoid W.part W.c W.proper (.inr ⟨rfl,three.2⟩)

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
        (B.order=49 ∧ Nonempty (OneHeptagonTerminal G))) := by
  obtain ⟨c,D,B,member,lower,floor,two,noCycle,noStable,noSix,paths⟩ :=
    C13ColourOrder49MixedFrontier.reduce colour symm avoid
  refine ⟨c,D,B,member,lower,floor,two,noCycle,noStable,noSix,?_⟩
  rcases paths with triangle|⟨order,⟨T⟩⟩
  · exact .inl triangle
  have bound : C13OddRimBudget.manuscriptFloor B.order=392 := by rw [order];decide
  exact .inr ⟨order,restrict T order (bound ▸ floor) noCycle⟩

#print axioms reduce
end Erdos556External.C13ColourOrder49OneHeptagonFrontier
