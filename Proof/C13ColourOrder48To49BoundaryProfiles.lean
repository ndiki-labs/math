module
import all C13ColourOrder48To49LongProfiles
import all C13Order48To49BoundaryReturns

namespace Erdos556External.C13ColourOrder48To49BoundaryProfiles

open RamseyC12
open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13Order48To49BoundaryContactPaths (len crown)
open C13Order48To49BoundaryReturns (order size)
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
    (m : Fin 3) (atOrder : n=order m) (kind : T.a=crown m) (long : T.route.length=len m)
    (avoid : ¬G.ContainsCycle 13) (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount) :
    False := by
  have upper : n≤49 := atOrder.trans_le ((by decide : ∀ i : Fin 3,order i≤49) m)
  obtain ⟨balance,_,_,_,_,_⟩ :=
    C13SmallCliqueBudget.paid T S.debits S.index S.actual upper avoid
  have markPart : marked T⊆exterior T := Finset.filter_subset _ _
  have lightCount : (light T).card=(exterior T).card-(marked T).card :=
    Finset.card_sdiff_of_subset markPart
  have markCount := Finset.card_le_card markPart
  have cliqueSize := congrArg clique kind
  have width : (exterior T).card=size m := by unfold size;omega
  have numerical : ∀ i : Fin 3,
      C13OddRimBudget.manuscriptFloor (order i)=C13Order48To49BoundaryReturns.floor i := by decide +kernel
  exact C13Order48To49BoundaryReturns.excludes T m kind long width avoid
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
          (T.a=1→T.route.length≤16) ∧ (T.a=2→T.route.length≤17)) ∧
        (B.order=49→(T.a=1→T.route.length≤18) ∧ (T.a=2→T.route.length≤19))) ∨
        (B.order=49 ∧ Nonempty (TerminalProfiles G))) := by
  obtain ⟨c,D,B,member,lower,floor,two,noCycle,noStable,noSix,paths⟩ :=
    C13ColourOrder48To49LongProfiles.reduce colour symm avoid
  refine ⟨c,D,B,member,lower,floor,two,noCycle,noStable,noSix,?_⟩
  rcases paths with ⟨T,⟨S⟩,previous48,previous49⟩|terminal
  · refine .inl ⟨T,⟨S⟩,fun at48=>⟨(previous48 at48).1,?_,?_⟩,fun at49=>⟨?_,previous49 at49⟩⟩
    · intro four
      have hi := (previous48 at48).2.1 four
      by_contra! wrong
      exact forbidden S 0 at48 four (by change T.route.length=17;omega) noCycle floor
    · intro five
      have hi := (previous48 at48).2.2 five
      by_contra! wrong
      exact forbidden S 1 at48 five (by change T.route.length=18;omega) noCycle floor
    intro four
    have hi : T.route.length≤19 := S.length.trans_eq (by rw [four,at49];decide)
    by_contra! wrong
    exact forbidden S 2 at49 four (by change T.route.length=19;omega) noCycle floor
  exact .inr terminal

#print axioms reduce
end Erdos556External.C13ColourOrder48To49BoundaryProfiles
