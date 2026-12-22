module
import all C13ColourOrder46NoTriangleTwelve
import all C13Order46TriangleElevenSmallChord
import all C13Order46ShortLightProfiles
import all C13Order46FourFourteen
import all C13Order46FiveThirteen
import all C13Order46FiveFourteen
import all C13Order46FiveFifteen
import all C13Order46LongReturns

/-! Christian Hissibini, private. Preserve the actual dense colour block and
record precisely the remaining shortest returns at order 46. -/
namespace Erdos556External.C13ColourOrder46Reduced

open RamseyC12
open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13SmallCliquePhysicalCut (exterior marked light)
open C13SmallCliqueMarkedBlocks (clique)
open C13SmallCliqueProfileNumbers (ceiling)
open C13SmallCliqueChordCap (present)
open C13ColourBlockFrontier (booleanView)
open C13BipartiteBlock (StableCap)
open C13ColourTerminalTwoOrMixed (TwoOrMixed)
open C12ShortCircumference (relation)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 0

def Residual {n : Nat} {G : Graph n} (T : Triangular G) : Prop :=
  (T.a=0 ∧ ((T.route.length=11 ∧ G.edgeCountIn (exterior T).toList≤226 ∧
    present T≠∅ ∧ ∀ P : C13Order45MaxChord.Pick T,3≤C13Order45MaxChord.skip P.code) ∨
    T.route.length=13 ∨ T.route.length=14)) ∨
  ((T.a=1 ∨ T.a=2) ∧ T.route.length=11)

theorem shape {n : Nat} {G : Graph n} {T : Triangular G} (S : Survives T)
    (order : n=46) (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount)
    (avoid : ¬G.ContainsCycle 13) (noTwelve : T.a=0→T.route.length≠12) : Residual T := by
  subst n
  change 386≤G.edgeCount at dense
  have lo := T.long
  have hi := S.length
  obtain ⟨balance,_,_,_,_,_⟩ :=
    C13SmallCliqueBudget.paid T S.debits S.index S.actual (by decide) avoid
  have mSub : marked T⊆exterior T := Finset.filter_subset _ _
  have lc : (light T).card=(exterior T).card-(marked T).card := Finset.card_sdiff_of_subset mSub
  have mc := Finset.card_le_card mSub
  have split : T.a=0 ∨ T.a=1 ∨ T.a=2 :=
    (by decide : ∀ a : Fin 3,a=0 ∨ a=1 ∨ a=2) T.a
  rcases split with tri|four|five
  · have ck : clique T.a=3 := by rw [tri];decide
    have top : T.route.length≤15 := hi.trans_eq (by rw [tri];decide)
    have admissible := noTwelve tri
    have cases : T.route.length=11 ∨ T.route.length=13 ∨ T.route.length=14 ∨ T.route.length=15 := by omega
    rcases cases with eleven|thirteen|fourteen|fifteen
    · have width : (exterior T).card=31 := by omega
      have cap := C13Order46TriangleElevenDense.sparse T tri eleven width avoid dense
      have nonempty : present T≠∅ := fun empty=>
        C13Order46TriangleElevenSmallChord.excludes T tri eleven width avoid dense (.inl empty)
      have lower (P : C13Order45MaxChord.Pick T) : 3≤C13Order45MaxChord.skip P.code := by
        by_contra! low
        exact C13Order46TriangleElevenSmallChord.excludes T tri eleven width avoid dense (.inr ⟨P,by omega⟩)
      exact .inl ⟨tri,.inl ⟨eleven,cap,nonempty,lower⟩⟩
    · exact .inl ⟨tri,.inr (.inl thirteen)⟩
    · exact .inl ⟨tri,.inr (.inr fourteen)⟩
    have width : (exterior T).card=C13Order46LongReturns.size 0 := by
      change (exterior T).card=27
      omega
    exact (C13Order46LongReturns.excludes T 0 tri fifteen width avoid dense).elim
  · have ck : clique T.a=4 := by rw [four];decide
    have top : T.route.length≤15 := hi.trans_eq (by rw [four];decide)
    have cases : T.route.length=11 ∨ T.route.length=12 ∨ T.route.length=13 ∨
        T.route.length=14 ∨ T.route.length=15 := by omega
    rcases cases with eleven|twelve|thirteen|fourteen|fifteen
    · exact .inr ⟨.inl four,eleven⟩
    · exact (C13Order46ShortLightProfiles.fourTwelve T four twelve (by omega) avoid dense).elim
    · exact (C13Order46ShortLightProfiles.fourThirteen T four thirteen (by omega) avoid dense).elim
    · have width : (exterior T).card=C13Order46FourFourteen.size T.a := by
        rw [four]
        change (exterior T).card=27
        omega
      exact (C13Order46FourFourteen.excludes T four fourteen width avoid dense).elim
    have width : (exterior T).card=C13Order46LongReturns.size 1 := by
      change (exterior T).card=26
      omega
    exact (C13Order46LongReturns.excludes T 1 four fifteen width avoid dense).elim
  have ck : clique T.a=5 := by rw [five];decide
  have top : T.route.length≤17 := hi.trans_eq (by rw [five];decide)
  have cases : T.route.length=11 ∨ T.route.length=12 ∨ T.route.length=13 ∨ T.route.length=14 ∨
      T.route.length=15 ∨ T.route.length=16 ∨ T.route.length=17 := by omega
  rcases cases with eleven|twelve|thirteen|fourteen|fifteen|sixteen|seventeen
  · exact .inr ⟨.inr five,eleven⟩
  · exact (C13Order46ShortLightProfiles.fiveTwelve T five twelve (by omega) avoid dense).elim
  · exact (C13Order46FiveThirteen.excludes T five thirteen (by omega) avoid dense).elim
  · exact (C13Order46FiveFourteen.excludes T five fourteen (by omega) avoid dense).elim
  · exact (C13Order46FiveFifteen.excludes T five fifteen (by omega) avoid dense).elim
  · have width : (exterior T).card=C13Order46LongReturns.size 2 := by
      change (exterior T).card=24
      omega
    exact (C13Order46LongReturns.excludes T 2 five sixteen width avoid dense).elim
  have width : (exterior T).card=C13Order46LongReturns.size 3 := by
    change (exterior T).card=23
    omega
  exact (C13Order46LongReturns.excludes T 3 five seventeen width avoid dense).elim

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) : ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 46≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 6 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      ((∃ T : Triangular G,Nonempty (Survives T) ∧ (B.order=46→Residual T)) ∨
        (B.order=49 ∧ Nonempty (TwoOrMixed G))) := by
  obtain ⟨c,D,B,member,next,floor,two,noCycle,noStable,noSix,paths⟩ :=
    C13ColourOrder46NoTriangleTwelve.reduce colour symm avoid
  refine ⟨c,D,B,member,next,floor,two,noCycle,noStable,noSix,?_⟩
  rcases paths with ⟨T,⟨S⟩,noTwelve⟩|pentagons
  · exact .inl ⟨T,⟨S⟩,fun order=>shape S order floor noCycle (noTwelve order)⟩
  exact .inr pentagons

#print axioms reduce
end Erdos556External.C13ColourOrder46Reduced
