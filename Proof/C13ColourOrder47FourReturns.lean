module
import all C13ColourOrder47NoFiveClique
import all C13Order47FourTwelve
import all C13Order47FourFifteen

/-! Christian Hissibini, private. At order 47 a maximal four-clique
can survive only on an eleven- or fourteen-edge return. -/
namespace Erdos556External.C13ColourOrder47FourReturns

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

private theorem fourReturns {n : Nat} {G : Graph n} {T : Triangular G} (S : Survives T)
    (order : n=47) (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount)
    (avoid : ¬G.ContainsCycle 13) (four : T.a=1) (top : T.route.length≤15)
    (noThirteen : T.route.length≠13) : T.route.length=11 ∨ T.route.length=14 := by
  subst n
  change 389≤G.edgeCount at dense
  obtain ⟨balance,_,_,_,_,_⟩ :=
    C13SmallCliqueBudget.paid T S.debits S.index S.actual (by decide) avoid
  have mSub : marked T⊆exterior T := Finset.filter_subset _ _
  have lc : (light T).card=(exterior T).card-(marked T).card := Finset.card_sdiff_of_subset mSub
  have mc := Finset.card_le_card mSub
  have ck : clique T.a=4 := by rw [four];decide
  have noTwelve (eq : T.route.length=12) : False :=
    C13Order47FourTwelve.excludes T four eq (by omega) avoid dense
  have noFifteen (eq : T.route.length=15) : False :=
    C13Order47FourFifteen.excludes T four eq (by omega) avoid dense
  have low := T.long
  have options : T.route.length=11 ∨ T.route.length=12 ∨ T.route.length=13 ∨
      T.route.length=14 ∨ T.route.length=15 := by omega
  rcases options with e|e|e|e|e
  · exact .inl e
  · exact (noTwelve e).elim
  · exact (noThirteen e).elim
  · exact .inr e
  exact (noFifteen e).elim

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
        (B.order=47→T.route.length≤15 ∧ T.a≠2 ∧
          (T.a=1→T.route.length=11 ∨ T.route.length=14))) ∨
        (B.order=49 ∧ Nonempty (TerminalProfiles G))) := by
  obtain ⟨c,D,B,member,next,floor,two,noCycle,noStable,noSix,paths⟩ :=
    C13ColourOrder47NoFiveClique.reduce colour symm avoid
  refine ⟨c,D,B,member,next,floor,two,noCycle,noStable,noSix,?_⟩
  rcases paths with ⟨T,⟨S⟩,known⟩|terminal
  · refine .inl ⟨T,⟨S⟩,fun order=>?_⟩
    obtain ⟨top,five,four⟩ := known order
    exact ⟨top,five,fun kind=>fourReturns S order floor noCycle kind top (four kind)⟩
  exact .inr terminal

#print axioms reduce
end Erdos556External.C13ColourOrder47FourReturns
