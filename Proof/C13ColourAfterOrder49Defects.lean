module
import all C13ColourOrder49TwoPentagonDefects

/-! Christian Hissibini, private. The checked constraints on the
two-pentagon remainder apply to the actual block of the dense colour. -/
namespace Erdos556External.C13ColourAfterOrder49Defects

open RamseyC12 C12RostaFrame C13ShortestOddRim
open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13ColourBlockFrontier (booleanView)
open C13BipartiteBlock (StableCap)
open C13ColourTerminalTwoOrMixed (TwoOrMixed)
open C12ShortCircumference (relation)
open C13BipartiteDefects (side)
open C13RimCutContacts (count)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 0

noncomputable local instance : Fintype (Option (Fin 2)) :=
  C13PentagonPartitionBudget.optionFintype

structure TerminalProfiles {n : Nat} (G : Graph n) where
  terminal : TwoOrMixed G
  remaining : terminal.witness.witness.witness.frame.removed=[5,5] →
    let W := terminal.witness.witness.witness
    let defect := 380-(G.induced W.label W.label.injective).edgeCount
    ∃ P : Fin 2→Rim G 5,
      (∀ {i j},i≠j → Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices)) ∧
      (∀ i,Disjoint (Set.range (P i).vertices) (Set.range W.label)) ∧
      (Finset.univ : Finset (Option (Fin 2))).biUnion
          (C13PentagonPartitionBudget.block P W.label)=Finset.univ ∧
      (side W.part W.c).card=19 ∧ (side W.part (!W.c)).card=20 ∧
      16<defect ∧ defect≤164 ∧ (count (P 0) (P 1)=1 →
        defect≤155 ∧ ¬(108≤defect ∧ defect≤110) ∧ ¬(120≤defect ∧ defect≤139))

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) : ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 47≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 6 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      ((∃ T : Triangular G,Nonempty (Survives T) ∧
        (B.order=47→T.route.length≤15 ∧ (T.a=2→T.route.length≠14))) ∨
        (B.order=49 ∧ Nonempty (TerminalProfiles G))) := by
  obtain ⟨c,D,B,member,next,floor,two,noCycle,noStable,noSix,paths⟩ :=
    C13ColourOrder47ShorterReturns.reduce colour symm avoid
  refine ⟨c,D,B,member,next,floor,two,noCycle,noStable,noSix,?_⟩
  rcases paths with triangle|⟨order,⟨T⟩⟩
  · exact .inl triangle
  exact .inr ⟨order,⟨⟨T,fun pure =>
    C13ColourOrder49TwoPentagonDefects.defects T order floor two noCycle pure⟩⟩⟩

#print axioms reduce
end Erdos556External.C13ColourAfterOrder49Defects
