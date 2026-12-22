module
import all C13ColourAfterOrder45
import all C13Order46TriangleTwelve

/-! Christian Hissibini, private. On the actual dense colour block of
order 46, a triangle cannot have a shortest long return of length 12. -/
namespace Erdos556External.C13ColourOrder46NoTriangleTwelve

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

theorem shape {n : Nat} {G : Graph n} {T : Triangular G} (S : Survives T)
    (order : n=46) (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount)
    (avoid : ¬G.ContainsCycle 13) (tri : T.a=0) : T.route.length≠12 := by
  subst n
  change 386≤G.edgeCount at dense
  intro twelve
  obtain ⟨balance,_,_,_,_,_⟩ :=
    C13SmallCliqueBudget.paid T S.debits S.index S.actual (by decide) avoid
  have ck : clique T.a=3 := by rw [tri];decide
  have sub : marked T⊆exterior T := Finset.filter_subset _ _
  have lc : (light T).card=(exterior T).card-(marked T).card := Finset.card_sdiff_of_subset sub
  have mc := Finset.card_le_card sub
  exact C13Order46TriangleTwelve.excludes T tri twelve (by omega) avoid dense

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) : ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 46≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 6 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      ((∃ T : Triangular G,Nonempty (Survives T) ∧
          (B.order=46→T.a=0→T.route.length≠12)) ∨
        (B.order=49 ∧ Nonempty (TwoOrMixed G))) := by
  obtain ⟨c,D,B,member,next,floor,two,noCycle,noStable,noSix,paths⟩ :=
    C13ColourAfterOrder45.reduce colour symm avoid
  refine ⟨c,D,B,member,next,floor,two,noCycle,noStable,noSix,?_⟩
  rcases paths with ⟨T,⟨S⟩⟩|pentagons
  · exact .inl ⟨T,⟨S⟩,fun order tri=>shape S order floor noCycle tri⟩
  exact .inr pentagons

#print axioms reduce
end Erdos556External.C13ColourOrder46NoTriangleTwelve
