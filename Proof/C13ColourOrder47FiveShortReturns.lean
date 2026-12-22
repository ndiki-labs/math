module
import all C13ColourAfterOrder49Defects
import all C13Order47FiveThirteen
import all C13Order47FiveFifteen

/-! Christian Hissibini, private. The actual order-47 five-clique
now requires an 11- or 12-edge return. -/
namespace Erdos556External.C13ColourOrder47FiveShortReturns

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

theorem short {n : Nat} {G : Graph n} {T : Triangular G} (S : Survives T)
    (order : n=47) (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount)
    (avoid : ¬G.ContainsCycle 13) (five : T.a=2) (top : T.route.length≤15)
    (noFourteen : T.route.length≠14) : T.route.length≤12 := by
  subst n
  change 389≤G.edgeCount at dense
  obtain ⟨balance,_,_,_,_,_⟩ :=
    C13SmallCliqueBudget.paid T S.debits S.index S.actual (by decide) avoid
  have mSub : marked T⊆exterior T := Finset.filter_subset _ _
  have lc : (light T).card=(exterior T).card-(marked T).card := Finset.card_sdiff_of_subset mSub
  have mc := Finset.card_le_card mSub
  have ck : clique T.a=5 := by rw [five];decide
  by_contra! extra
  have endpoint : T.route.length=13 ∨ T.route.length=15 := by omega
  rcases endpoint with thirteen|fifteen
  · exact C13Order47FiveThirteen.excludes T five thirteen (by omega) avoid dense
  exact C13Order47FiveFifteen.excludes T five fifteen (by omega) avoid dense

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
        (B.order=47→T.route.length≤15 ∧ (T.a=2→T.route.length≤12))) ∨
        (B.order=49 ∧ Nonempty (TerminalProfiles G))) := by
  obtain ⟨c,D,B,member,next,floor,two,noCycle,noStable,noSix,paths⟩ :=
    C13ColourAfterOrder49Defects.reduce colour symm avoid
  refine ⟨c,D,B,member,next,floor,two,noCycle,noStable,noSix,?_⟩
  rcases paths with ⟨T,⟨S⟩,known⟩|terminal
  · refine .inl ⟨T,⟨S⟩,fun order=>?_⟩
    obtain ⟨top,noFourteen⟩ := known order
    exact ⟨top,fun five=>short S order floor noCycle five top (noFourteen five)⟩
  exact .inr terminal

#print axioms reduce
end Erdos556External.C13ColourOrder47FiveShortReturns
