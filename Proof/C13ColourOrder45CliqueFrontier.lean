module
import all C13Order45FiveCliqueEnd
import all C13Order45ShortLightProfiles
import all C13Order45FiveThirteen
import all C13Order45FiveFourteen
import all C13Order45FiveFifteen
import all C13Order45FiveSixteen
import all C13Order45FourCliqueEnd
import all C13Order45TuranReturn

/-! Christian Hissibini, private. The order-45 block in the original
colouring cannot have a five-clique. At a four-clique, only the eleven-
and fourteen-edge returns remain, and the twenty-four-mark case of
the eleven-edge return is excluded. -/
namespace Erdos556External.C13ColourOrder45CliqueFrontier

open RamseyC12
open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13SmallCliquePhysicalCut (exterior marked light)
open C13SmallCliqueMarkedBlocks (clique)
open C13SmallCliqueProfileNumbers (ceiling)
open C13ColourBlockFrontier (booleanView)
open C13BipartiteBlock (StableCap)
open C13ColourTerminalTwoOrMixed (TwoOrMixed)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

def Residual {n : Nat} {G : Graph n} (T : Triangular G) : Prop :=
  T.a=0 ∨ T.a=1 ∧
    ((T.route.length=11 ∧ (marked T).card≠24) ∨ T.route.length=14)

theorem shape {n : Nat} {G : Graph n} {T : Triangular G} (S : Survives T) (order : n=45)
    (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount) (avoid : ¬G.ContainsCycle 13) :
    Residual T := by
  subst n
  change 382≤G.edgeCount at dense
  have lo := T.long
  have hi := S.length
  obtain ⟨balance,_,_,_,_,_,_⟩ :=
    C13SmallCliqueBudget.paid T S.debits S.index S.actual (by decide) avoid
  have sub : marked T⊆exterior T := Finset.filter_subset _ _
  have lc : (light T).card=(exterior T).card-(marked T).card := Finset.card_sdiff_of_subset sub
  have mc := Finset.card_le_card sub
  have split : T.a=0 ∨ T.a=1 ∨ T.a=2 := by
    have h : ∀ a : Fin 3,a=0 ∨ a=1 ∨ a=2 := by decide +kernel
    exact h T.a
  rcases split with tri|four|five
  · exact .inl tri
  · have ck : clique T.a=4 := by rw [four];decide
    have top : T.route.length≤14 := hi.trans_eq (by rw [four];decide)
    have shape : T.route.length=11 ∨ T.route.length=12 ∨ T.route.length=13 ∨ T.route.length=14 := by omega
    rcases shape with h|h|h|h
    · refine .inr ⟨four,.inl ⟨h,?_⟩⟩
      intro marks
      exact C13Order45FourCliqueEnd.excludes T four h marks (by omega) avoid dense
    · exact (C13Order45ShortLightProfiles.fourTwelve T four h (by omega) avoid dense).elim
    · exact (C13Order45ShortLightProfiles.fourThirteen T four h (by omega) avoid dense).elim
    exact .inr ⟨four,.inr h⟩
  have ck : clique T.a=5 := by rw [five];decide
  have top : T.route.length≤16 := hi.trans_eq (by rw [five];decide)
  have lengths : T.route.length=11 ∨ T.route.length=12 ∨ T.route.length=13 ∨
      T.route.length=14 ∨ T.route.length=15 ∨ T.route.length=16 := by omega
  exfalso
  rcases lengths with h|h|h|h|h|h
  · exact C13Order45FiveCliqueEnd.excludes T five h (by omega) avoid dense
  · exact C13Order45ShortLightProfiles.fiveTwelve T five h (by omega) avoid dense
  · exact C13Order45FiveThirteen.excludes T five h (by omega) avoid dense
  · exact C13Order45FiveFourteen.excludes T five h (by omega) avoid dense
  · exact C13Order45FiveFifteen.excludes T five h (by omega) avoid dense
  exact C13Order45FiveSixteen.excludes T five h (by omega) avoid dense

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) : ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 45≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 6 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      ((∃ T : Triangular G,Nonempty (Survives T) ∧ (B.order=45→Residual T)) ∨
        (B.order=49 ∧ Nonempty (TwoOrMixed G))) := by
  obtain ⟨c,D,B,member,lower,floor,two,noCycle,noStable,noSix,paths⟩ :=
    C13ColourAfterOrder44.reduce colour symm avoid
  refine ⟨c,D,B,member,lower,floor,two,noCycle,noStable,noSix,?_⟩
  rcases paths with ⟨T,⟨S⟩⟩|pentagons
  · exact .inl ⟨T,⟨S⟩,fun h=>shape S h floor noCycle⟩
  exact .inr pentagons

#print axioms reduce
end Erdos556External.C13ColourOrder45CliqueFrontier
