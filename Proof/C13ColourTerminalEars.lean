module
import all C13ColourLastFourEars
import all C13TerminalTriangle

/-! Exclude the largest remaining triangular ear at each terminal order. -/
namespace Erdos556External.C13ColourTerminalEars

open RamseyC12
open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13ColourOrder48TriangleEleven (LargeExterior)
open C13SmallCliqueMarkedBlocks (clique)
open C13SmallCliquePhysicalCut (exterior marked light)
open C13ColourBlockFrontier (booleanView)
open C13BipartiteBlock (StableCap)
open C12ShortCircumference (relation)
open C13TerminalTriangleProfiles (len floor)

private def order (mode : Fin 2) : Nat := 48+mode.val
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 0

private theorem excludes {n : Nat} {G : Graph n} {T : Triangular G} (S : Survives T)
    (mode : Fin 2) (atOrder : n=order mode) (shape : T.a=0)
    (length : T.route.length=len mode) (avoid : ¬G.ContainsCycle 13)
    (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount) : False := by
  have fit : ∀ m : Fin 2,order m≤49 := by decide
  obtain ⟨balance,_,_,_,_,_⟩ := C13SmallCliqueBudget.paid T S.debits S.index S.actual
    (atOrder.trans_le (fit mode)) avoid
  let W := exterior T
  let M := marked T
  let L := light T
  have mSub : M⊆W := Finset.filter_subset _ _
  have markFit := Finset.card_le_card mSub
  have lSize : L.card=W.card-M.card := Finset.card_sdiff_of_subset mSub
  change clique T.a+T.route.length+1+M.card+L.card=n at balance
  have cliqueSize : clique T.a=3 := by rw [shape];rfl
  have width : W.card=28 := by
    have final : n=48+mode.val := atOrder
    have span : T.route.length=16+mode.val := length
    clear * - balance cliqueSize markFit lSize final span
    omega
  have exactFloor : C13OddRimBudget.manuscriptFloor n=floor mode :=
    (congrArg C13OddRimBudget.manuscriptFloor atOrder).trans
      ((by decide : ∀ m : Fin 2,C13OddRimBudget.manuscriptFloor (order m)=floor m) mode)
  have claim : floor mode≤G.edgeCount := exactFloor ▸ dense
  exact C13TerminalTriangle.excludes T mode shape length width avoid claim

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) : ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H, ∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 48≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 6 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      (∃ T : Triangular G,Nonempty (Survives T) ∧
        (B.order=48→T.route.length≤15) ∧
        (B.order=49→T.route.length≤16) ∧
        (B.order=48→T.a=0→T.route.length=11→LargeExterior T)) := by
  obtain ⟨c,D,B,mem,lo,floor,two,noCycle,stable,noSix,T,⟨S⟩,at48,at49,out⟩ :=
    C13ColourLastFourEars.reduce colour symm avoid
  have pair48 (order48 : B.order=48) : T.route.length≤15 := by
    by_cases tri : T.a=0
    · have top := (at48 order48).1 tri
      by_contra! long
      exact excludes S 0 order48 tri (by change T.route.length=16;omega) noCycle floor
    exact (at48 order48).2 tri
  have pair49 (order49 : B.order=49) : T.route.length≤16 := by
    by_cases tri : T.a=0
    · have top := (at49 order49).1
      by_contra! long
      exact excludes S 1 order49 tri (by change T.route.length=17;omega) noCycle floor
    exact (at49 order49).2 tri
  exact ⟨c,D,B,mem,lo,floor,two,noCycle,stable,noSix,T,⟨S⟩,pair48,pair49,out⟩

#print axioms reduce
end Erdos556External.C13ColourTerminalEars
