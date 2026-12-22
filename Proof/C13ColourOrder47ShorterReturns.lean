module
import all C13ColourAfterOrder46
import all C13Order47LongReturns
import all C13Order47FiveFourteen

/-! Christian Hissibini, private. An order-47 triangular witness
has a return of length at most fifteen in each clique class. -/
namespace Erdos556External.C13ColourOrder47ShorterReturns

open RamseyC12
open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13SmallCliquePhysicalCut (exterior marked light)
open C13SmallCliqueMarkedBlocks (clique)
open C13ColourBlockFrontier (booleanView)
open C13BipartiteBlock (StableCap)
open C13ColourTerminalTwoOrMixed (TwoOrMixed)
open C12ShortCircumference (relation)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 0

theorem short {n : Nat} {G : Graph n} {T : Triangular G} (S : Survives T)
    (order : n=47) (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount)
    (avoid : ¬G.ContainsCycle 13) : T.route.length≤15 := by
  subst n
  change 389≤G.edgeCount at dense
  have hi := S.length
  obtain ⟨balance,_,_,_,_,_⟩ :=
    C13SmallCliqueBudget.paid T S.debits S.index S.actual (by decide) avoid
  have mSub : marked T⊆exterior T := Finset.filter_subset _ _
  have lc : (light T).card=(exterior T).card-(marked T).card := Finset.card_sdiff_of_subset mSub
  have mc := Finset.card_le_card mSub
  have split : T.a=0 ∨ T.a=1 ∨ T.a=2 :=
    (by decide : ∀ a : Fin 3,a=0 ∨ a=1 ∨ a=2) T.a
  by_contra! beyond
  rcases split with tri|four|five
  · have ck : clique T.a=3 := by rw [tri];decide
    have length : T.route.length=16 := by
      have top : T.route.length≤16 := hi.trans_eq (by rw [tri];decide)
      omega
    exact C13Order47LongReturns.excludes T 0 tri length (by
      change (exterior T).card=27
      omega) avoid dense
  · have ck : clique T.a=4 := by rw [four];decide
    have length : T.route.length=16 := by
      have top : T.route.length≤16 := hi.trans_eq (by rw [four];decide)
      omega
    exact C13Order47LongReturns.excludes T 1 four length (by
      change (exterior T).card=26
      omega) avoid dense
  have ck : clique T.a=5 := by rw [five];decide
  have top : T.route.length≤18 := hi.trans_eq (by rw [five];decide)
  have cases : T.route.length=16 ∨ T.route.length=17 ∨ T.route.length=18 := by omega
  rcases cases with sixteen|seventeen|eighteen
  · exact C13Order47LongReturns.excludes T 4 five sixteen (by
      change (exterior T).card=25
      omega) avoid dense
  · exact C13Order47LongReturns.excludes T 2 five seventeen (by
      change (exterior T).card=24
      omega) avoid dense
  exact C13Order47LongReturns.excludes T 3 five eighteen (by
    change (exterior T).card=23
    omega) avoid dense

theorem noFourteen {n : Nat} {G : Graph n} {T : Triangular G} (S : Survives T)
    (order : n=47) (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount)
    (avoid : ¬G.ContainsCycle 13) (five : T.a=2) : T.route.length≠14 := by
  intro length
  subst n
  change 389≤G.edgeCount at dense
  obtain ⟨balance,_,_,_,_,_⟩ :=
    C13SmallCliqueBudget.paid T S.debits S.index S.actual (by decide) avoid
  have mSub : marked T⊆exterior T := Finset.filter_subset _ _
  have lc : (light T).card=(exterior T).card-(marked T).card := Finset.card_sdiff_of_subset mSub
  have mc := Finset.card_le_card mSub
  have ck : clique T.a=5 := by rw [five];decide
  exact C13Order47FiveFourteen.excludes T five length (by omega) avoid dense

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) : ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 47≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 6 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      ((∃ T : Triangular G,Nonempty (Survives T) ∧ (B.order=47→T.route.length≤15 ∧ (T.a=2→T.route.length≠14))) ∨
        (B.order=49 ∧ Nonempty (TwoOrMixed G))) := by
  obtain ⟨c,D,B,member,next,floor,two,noCycle,noStable,noSix,paths⟩ :=
    C13ColourAfterOrder46.reduce colour symm avoid
  refine ⟨c,D,B,member,next,floor,two,noCycle,noStable,noSix,?_⟩
  rcases paths with ⟨T,⟨S⟩⟩|terminal
  · exact .inl ⟨T,⟨S⟩,fun order=>⟨short S order floor noCycle,noFourteen S order floor noCycle⟩⟩
  exact .inr terminal

#print axioms reduce
end Erdos556External.C13ColourOrder47ShorterReturns
