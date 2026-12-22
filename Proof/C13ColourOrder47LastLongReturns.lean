module
import all C13ColourOrder47FourReturns
import all C13Order47FourFourteen
import all C13Order47TriangleFifteen

/-! Christian Hissibini, private. At order 47 a maximal four-clique can survive only
on an eleven-edge return, and a triangle has at most fourteen edges in its return. -/
namespace Erdos556External.C13ColourOrder47LastLongReturns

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

private theorem width {n : Nat} {G : Graph n} {T : Triangular G} (S : Survives T)
    (avoid : ¬G.ContainsCycle 13) (upper : n≤49) :
    (exterior T).card + clique T.a + T.route.length + 1 = n := by
  obtain ⟨balance,_,_,_,_,_⟩ :=
    C13SmallCliqueBudget.paid T S.debits S.index S.actual upper avoid
  have mSub : marked T⊆exterior T := Finset.filter_subset _ _
  have lc : (light T).card=(exterior T).card-(marked T).card := Finset.card_sdiff_of_subset mSub
  have mc := Finset.card_le_card mSub
  omega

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
        (B.order=47→T.route.length≤14 ∧ T.a≠2 ∧
          (T.a=1→T.route.length=11))) ∨
        (B.order=49 ∧ Nonempty (TerminalProfiles G))) := by
  obtain ⟨c,D,B,member,next,floor,two,noCycle,noStable,noSix,paths⟩ :=
    C13ColourOrder47FourReturns.reduce colour symm avoid
  refine ⟨c,D,B,member,next,floor,two,noCycle,noStable,noSix,?_⟩
  rcases paths with ⟨T,⟨S⟩,known⟩|terminal
  · refine .inl ⟨T,⟨S⟩,fun order=>?_⟩
    obtain ⟨top,five,four⟩ := known order
    let G := booleanView ((RamseyC9.colourGraph colour symm c).induced B.vertex)
    have edgeFloor : 389≤G.edgeCount := by
      have eq : C13OddRimBudget.manuscriptFloor B.order=389 := by rw [order];rfl
      exact eq ▸ floor
    have count : (exterior T).card + clique T.a + T.route.length + 1=47 :=
      (width S noCycle (by omega)).trans order
    have onlyEleven (kind : T.a=1) : T.route.length=11 := by
      rcases four kind with ok|bad
      · exact ok
      have size : clique T.a=4 := by rw [kind];decide
      exact (C13Order47FourFourteen.excludes T kind bad (by omega) noCycle edgeFloor).elim
    refine ⟨?_,five,onlyEleven⟩
    by_contra! long
    have bad : T.route.length=15 := by omega
    have triangle : T.a=0 := by
      have split : T.a=0 ∨ T.a=1 ∨ T.a=2 := by
        have bound := T.a.isLt
        omega
      rcases split with h|h|h
      · exact h
      · have := onlyEleven h
        omega
      exact (five h).elim
    have size : clique T.a=3 := by rw [triangle];decide
    exact C13Order47TriangleFifteen.excludes T triangle bad (by omega) noCycle edgeFloor
  exact .inr terminal

#print axioms reduce
end Erdos556External.C13ColourOrder47LastLongReturns
