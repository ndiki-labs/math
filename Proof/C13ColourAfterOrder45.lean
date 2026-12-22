module
import all C13ColourOrder45TwoReturns
import all C13Order45TriangleEleven
import all C13Order45TriangleTwelve

/-! Christian Hissibini, private. Exclude order 45 in the real colour
class while keeping the same block, its stability bound and its witness. -/
namespace Erdos556External.C13ColourAfterOrder45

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

private theorem notOrder45 {n : Nat} {G : Graph n} {T : Triangular G} (S : Survives T)
    (order : n=45) (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount)
    (avoid : ¬G.ContainsCycle 13) (earlier : C13ColourOrder45TwoReturns.Residual T) : False := by
  subst n
  change 382≤G.edgeCount at dense
  obtain ⟨tri,returns⟩ := earlier
  obtain ⟨balance,_,_,_,_,_⟩ :=
    C13SmallCliqueBudget.paid T S.debits S.index S.actual (by decide) avoid
  have ck : clique T.a=3 := by rw [tri];decide
  have sub : marked T⊆exterior T := Finset.filter_subset _ _
  have lc : (light T).card=(exterior T).card-(marked T).card := Finset.card_sdiff_of_subset sub
  have mc := Finset.card_le_card sub
  rcases returns with eleven|twelve
  · exact C13Order45TriangleEleven.excludes T tri eleven (by omega) avoid dense
  exact C13Order45TriangleTwelve.excludes T tri twelve (by omega) avoid dense

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) : ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 46≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 6 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      ((∃ T : Triangular G,Nonempty (Survives T)) ∨
        (B.order=49 ∧ Nonempty (TwoOrMixed G))) := by
  obtain ⟨c,D,B,member,lower,floor,two,noCycle,noStable,noSix,paths⟩ :=
    C13ColourOrder45TwoReturns.reduce colour symm avoid
  rcases paths with ⟨T,⟨S⟩,earlier⟩|pentagons
  · have next : 46≤B.order := by
      by_contra! small
      have order : B.order=45 := by omega
      exact notOrder45 S order floor noCycle (earlier order)
    exact ⟨c,D,B,member,next,floor,two,noCycle,noStable,noSix,.inl ⟨T,⟨S⟩⟩⟩
  exact ⟨c,D,B,member,(by have := pentagons.1;omega),floor,two,noCycle,noStable,noSix,.inr pentagons⟩

#print axioms reduce
end Erdos556External.C13ColourAfterOrder45
