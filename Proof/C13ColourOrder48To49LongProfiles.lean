module
import all C13ColourOrders48To49
import all C13Order48To49LongReturns

namespace Erdos556External.C13ColourOrder48To49LongProfiles

open RamseyC12
open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13Order48To49LongContactPaths (len crown)
open C13Order48To49LongReturns (order size)
open C13SmallCliquePhysicalCut (exterior marked light)
open C13SmallCliqueMarkedBlocks (clique)
open C13ColourBlockFrontier (booleanView)
open C13BipartiteBlock (StableCap)
open C13ColourAfterOrder49Defects (TerminalProfiles)
open C12ShortCircumference (relation)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 0

private theorem forbidden {n : Nat} {G : Graph n} {T : Triangular G} (S : Survives T)
    (m : Fin 4) (atOrder : n=order m) (kind : T.a=crown m) (long : T.route.length=len m)
    (avoid : ¬G.ContainsCycle 13) (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount) :
    False := by
  have upper : n≤49 := atOrder.trans_le ((by decide : ∀ i : Fin 4,order i≤49) m)
  obtain ⟨balance,_,_,_,_,_⟩ :=
    C13SmallCliqueBudget.paid T S.debits S.index S.actual upper avoid
  have markPart : marked T⊆exterior T := Finset.filter_subset _ _
  have lightCount : (light T).card=(exterior T).card-(marked T).card :=
    Finset.card_sdiff_of_subset markPart
  have markCount := Finset.card_le_card markPart
  have cliqueSize := congrArg clique kind
  have width : (exterior T).card=size m := by unfold size;omega
  have numerical : ∀ i : Fin 4,
      C13OddRimBudget.manuscriptFloor (order i)=C13Order48To49LongReturns.floor i := by decide +kernel
  exact C13Order48To49LongReturns.excludes T m kind long width avoid
    (((congrArg C13OddRimBudget.manuscriptFloor atOrder).trans (numerical m)).symm.le.trans dense)

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) : ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 48≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 6 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      ((∃ T : Triangular G,Nonempty (Survives T) ∧
        (B.order=48→(T.a=0→T.route.length≤16) ∧
          (T.a=1→T.route.length≤17) ∧ (T.a=2→T.route.length≤18)) ∧
        (B.order=49→T.a=2→T.route.length≤19)) ∨
        (B.order=49 ∧ Nonempty (TerminalProfiles G))) := by
  obtain ⟨c,D,B,member,lower,floor,two,noCycle,noStable,noSix,paths⟩ :=
    C13ColourOrders48To49.reduce colour symm avoid
  refine ⟨c,D,B,member,lower,floor,two,noCycle,noStable,noSix,?_⟩
  rcases paths with ⟨T,⟨S⟩⟩|terminal
  · have budget := S.length
    refine .inl ⟨T,⟨S⟩,fun at48=>⟨?_,?_,?_⟩,?_⟩
    · intro tag
      have hi : T.route.length≤17 := budget.trans_eq (by rw [tag,at48];decide)
      by_contra! wrong
      exact forbidden S 0 at48 tag (by change T.route.length=17;omega) noCycle floor
    · intro tag
      have hi : T.route.length≤18 := budget.trans_eq (by rw [tag,at48];decide)
      by_contra! wrong
      exact forbidden S 1 at48 tag (by change T.route.length=18;omega) noCycle floor
    · intro tag
      have hi : T.route.length≤19 := budget.trans_eq (by rw [tag,at48];decide)
      by_contra! wrong
      exact forbidden S 2 at48 tag (by change T.route.length=19;omega) noCycle floor
    intro at49 tag
    have hi : T.route.length≤20 := budget.trans_eq (by rw [tag,at49];decide)
    by_contra! wrong
    exact forbidden S 3 at49 tag (by change T.route.length=20;omega) noCycle floor
  exact .inr terminal

#print axioms reduce
end Erdos556External.C13ColourOrder48To49LongProfiles
