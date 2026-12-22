module
import all C13ColourOrder46Reduced
import all C13Order46FiveEleven
import all C13Order46TriangleFourteen
import all C13Order46TriangleThirteen
import all C13Order46FourEleven

/-! Christian Hissibini, private. At order 46, retain only the
eleven-edge triangular return with an actual maximal chord of skip at least 3. -/
namespace Erdos556External.C13ColourOrder46OneFamily

open RamseyC12
open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13SmallCliquePhysicalCut (exterior marked light)
open C13SmallCliqueMarkedBlocks (clique)
open C13SmallCliqueChordCap (present)
open C13ColourBlockFrontier (booleanView)
open C13BipartiteBlock (StableCap)
open C13ColourTerminalTwoOrMixed (TwoOrMixed)
open C12ShortCircumference (relation)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 0

def Residual {n : Nat} {G : Graph n} (T : Triangular G) : Prop :=
  T.a=0 ∧ T.route.length=11 ∧ G.edgeCountIn (exterior T).toList≤226 ∧
    present T≠∅ ∧ ∀ P : C13Order45MaxChord.Pick T,3≤C13Order45MaxChord.skip P.code

theorem shape {n : Nat} {G : Graph n} {T : Triangular G} (S : Survives T)
    (order : n=46) (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount)
    (avoid : ¬G.ContainsCycle 13) (family : C13ColourOrder46Reduced.Residual T) : Residual T := by
  subst n
  change 386≤G.edgeCount at dense
  obtain ⟨balance,_,_,_,_,_⟩ :=
    C13SmallCliqueBudget.paid T S.debits S.index S.actual (by decide) avoid
  have mSub : marked T⊆exterior T := Finset.filter_subset _ _
  have lc : (light T).card=(exterior T).card-(marked T).card := Finset.card_sdiff_of_subset mSub
  have mc := Finset.card_le_card mSub
  rcases family with ⟨tri,short|early|late⟩|⟨four|five,eleven⟩
  · exact ⟨tri,short⟩
  · have ck : clique T.a=3 := by rw [tri];decide
    exact (C13Order46TriangleThirteen.excludes T tri early (by omega) avoid dense).elim
  · have ck : clique T.a=3 := by rw [tri];decide
    have w : C13Order46TriangleFourteen.size T.a=28 := by rw [tri];decide
    exact (C13Order46TriangleFourteen.excludes T tri late (by omega) avoid dense).elim
  · have ck : clique T.a=4 := by rw [four];decide
    exact (C13Order46FourEleven.excludes T four eleven (by omega) avoid dense).elim
  have ck : clique T.a=5 := by rw [five];decide
  exact (C13Order46FiveEleven.excludes T five eleven (by omega) avoid dense).elim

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
    C13ColourOrder46Reduced.reduce colour symm avoid
  refine ⟨c,D,B,member,next,floor,two,noCycle,noStable,noSix,?_⟩
  rcases paths with ⟨T,⟨S⟩,families⟩|terminal
  · exact .inl ⟨T,⟨S⟩,fun order=>shape S order floor noCycle (families order)⟩
  exact .inr terminal

#print axioms reduce
end Erdos556External.C13ColourOrder46OneFamily
