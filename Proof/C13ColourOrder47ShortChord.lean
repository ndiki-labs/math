module
import all C13ColourOrder47ElevenTriangle
import all C13Order47TriangleElevenLarge

/-! The remaining order-47 triangular return has eleven edges and
the induced core satisfies the bound for the short-chord case. -/
namespace Erdos556External.C13ColourOrder47ShortChord

open RamseyC12
open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13SmallCliquePhysicalCut (exterior marked light)
open C13SmallCliqueMarkedBlocks (clique)
open C13SmallCliqueChordCap (pathSet)
open C13CliqueNineShortBudget (cliqueSet)
open C13ColourBlockFrontier (booleanView)
open C13BipartiteBlock (StableCap)
open C13ColourAfterOrder49Defects (TerminalProfiles)
open C12ShortCircumference (relation)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 0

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
        (B.order=47→T.route.length=11 ∧ T.a=0 ∧
          G.edgeCountIn (pathSet T∪cliqueSet T.vertices).toList≤28 ∧
          (∀ P : C13Order45MaxChord.Pick T,C13Order45MaxChord.skip P.code≤2))) ∨
        (B.order=49 ∧ Nonempty (TerminalProfiles G))) := by
  obtain ⟨c,D,B,member,next,floor,two,noCycle,noStable,noSix,paths⟩ :=
    C13ColourOrder47ElevenTriangle.reduce colour symm avoid
  refine ⟨c,D,B,member,next,floor,two,noCycle,noStable,noSix,?_⟩
  rcases paths with ⟨T,⟨S⟩,known⟩|terminal
  · refine .inl ⟨T,⟨S⟩,fun order=>?_⟩
    obtain ⟨top,triangle⟩ := known order
    have minLen := T.long
    have eleven : T.route.length=11 := by omega
    refine ⟨eleven,triangle,?_⟩
    let G := booleanView ((RamseyC9.colourGraph colour symm c).induced B.vertex)
    have size : clique T.a=3 := by rw [triangle];decide
    obtain ⟨balance,_,_,_,_,_⟩ :=
      C13SmallCliqueBudget.paid T S.debits S.index S.actual (by omega) noCycle
    have mSub : marked T⊆exterior T := Finset.filter_subset _ _
    have lightCount : (light T).card=(exterior T).card-(marked T).card := Finset.card_sdiff_of_subset mSub
    have markCount := Finset.card_le_card mSub
    have width : (exterior T).card=32 := by omega
    have outside : (exterior T).Nonempty := Finset.card_pos.mp (by omega)
    have edgeFloor : 389≤G.edgeCount := by
      have eq : C13OddRimBudget.manuscriptFloor B.order=389 := by rw [order];rfl
      exact eq ▸ floor
    rcases C13Order47TriangleElevenCoreCheck.actualCap triangle eleven noCycle outside with core|⟨P,large,core⟩
    · refine ⟨core,fun P=>?_⟩
      by_contra! large
      exact C13Order47TriangleElevenLarge.excludes T triangle eleven width noCycle edgeFloor
        (core.trans (by decide)) P large
    exact (C13Order47TriangleElevenLarge.excludes T triangle eleven width noCycle edgeFloor core P large).elim
  exact .inr terminal

#print axioms reduce
end Erdos556External.C13ColourOrder47ShortChord
