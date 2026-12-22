module
import all C13ColourOrder47ShortChord
import all C13Order47TriangleElevenComplete

/-! The dense block in the actual C13 colouring has order 48 or 49.
This discharges the entire order-47 branch. -/
namespace Erdos556External.C13ColourOrders48To49

open RamseyC12
open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13SmallCliquePhysicalCut (exterior marked light)
open C13SmallCliqueMarkedBlocks (clique)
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
      B∈D.decomposition.blocks ∧ 48≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 6 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      ((∃ T : Triangular G,Nonempty (Survives T)) ∨ (B.order=49 ∧ Nonempty (TerminalProfiles G))) := by
  obtain ⟨c,D,B,member,next,floor,two,noCycle,noStable,noSix,paths⟩ :=
    C13ColourOrder47ShortChord.reduce colour symm avoid
  refine ⟨c,D,B,member,?_,floor,two,noCycle,noStable,noSix,?_⟩
  · by_contra! below
    have order : B.order=47 := by omega
    rcases paths with ⟨T,⟨S⟩,known⟩|⟨terminal,_⟩
    · obtain ⟨eleven,triangle,core,_⟩ := known order
      obtain ⟨balance,_,_,_,_,_⟩ :=
        C13SmallCliqueBudget.paid T S.debits S.index S.actual (by omega) noCycle
      have size : clique T.a=3 := by rw [triangle];decide
      have mSub : marked T⊆exterior T := Finset.filter_subset _ _
      have lightCount : (light T).card=(exterior T).card-(marked T).card :=
        Finset.card_sdiff_of_subset mSub
      have markCount := Finset.card_le_card mSub
      have width : (exterior T).card=32 := by omega
      have edgeFloor := (show C13OddRimBudget.manuscriptFloor B.order=389 by rw [order];rfl) ▸ floor
      exact C13Order47TriangleElevenComplete.excludes triangle eleven width noCycle edgeFloor core
    omega
  rcases paths with ⟨T,S,_⟩|terminal
  · exact .inl ⟨T,S⟩
  exact .inr terminal

#print axioms reduce
end Erdos556External.C13ColourOrders48To49
