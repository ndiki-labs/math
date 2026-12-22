module
import all C13Order49FiveSixPentagons

/-! Christian Hissibini, private. Any pure terminal family on the
actual order-49 block now consists of exactly two pentagons. -/
namespace Erdos556External.C13ColourTerminalTwoOrMixed

open Erdos556 RamseyC12 C13ColourBlockFrontier
open C12ShortCircumference (relation)
open C13BipartiteBlock (StableCap)
open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13ColourAfterFourPentagons (TerminalAfterFour)
open C13TerminalChain (Chain)
open C13ShortestOddRim (MissingShorterOdd)
set_option autoImplicit false

structure TwoOrMixed {n : Nat} (G : Graph n) where
  witness : TerminalAfterFour G
  pureExactlyTwo : ∀ t,witness.witness.witness.frame.removed=List.replicate t 5 → t=2

private theorem noShorter {n m t : Nat} {G : Graph n} {F : Fin m ↪ Fin n}
    (many : 0<t) (chain : Chain G m F (List.replicate t 5)) : MissingShorterOdd G 5 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt many)
  cases chain
  assumption

private theorem pure_two {n : Nat} (G : Graph n) (size : n=49) (T : TerminalAfterFour G)
    (avoid : ¬G.ContainsCycle 13) (dense : 392≤G.edgeCount) :
    ∀ t,T.witness.witness.frame.removed=List.replicate t 5→t=2 := by
  subst n
  intro t eq
  let W := T.witness.witness
  have lo := W.countRims
  change 2≤W.frame.removed.length at lo
  rw [eq,List.length_replicate] at lo
  have hi := W.few_of_pure t eq
  have c3 : t≠3 := by
    intro h
    subst t
    exact T.witness.excludeThreePentagons eq
  have c4 : t≠4 := by
    intro h
    subst t
    exact T.excludeFourPentagons eq
  by_contra other
  have within : t=5 ∨ t=6 := by omega
  have chain : Chain G W.frame.left W.label (List.replicate t 5) := eq ▸ W.chain
  exact C13Order49FiveSixPentagons.excludes G W.label chain within (noShorter (by omega) chain)
    avoid dense W.part W.c W.proper W.sorted W.largest

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) : ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 43≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 6 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      ((∃ T : Triangular G,Nonempty (Survives T)) ∨ (B.order=49 ∧ Nonempty (TwoOrMixed G))) := by
  obtain ⟨c,D,B,member,large,floor,two,noCycle,noStable,noSix,shape⟩ :=
    C13ColourAfterFourPentagons.reduce colour symm avoid
  refine ⟨c,D,B,member,large,floor,two,noCycle,noStable,noSix,?_⟩
  rcases shape with triangle|⟨nEq,⟨T⟩⟩
  · exact Or.inl triangle
  have eq : C13OddRimBudget.manuscriptFloor B.order=392 := by rw [nEq];decide
  exact Or.inr ⟨nEq,⟨⟨T,pure_two _ nEq T noCycle (eq ▸ floor)⟩⟩⟩

#print axioms reduce
end Erdos556External.C13ColourTerminalTwoOrMixed
