module
import all C13ColourOrder48TriangleEleven
import all C13TightAnchorReturn

/-! Exclude the nineteen-edge ear at a maximum clique of order five
in the real colour block at order 49. -/
namespace Erdos556External.C13ColourOrder49FiveNineteen

open RamseyC12
open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13ColourOrder48TriangleEleven (LargeExterior)
open C13SmallCliqueMarkedBlocks (clique)
open C13SmallCliquePhysicalCut (exterior marked light degree)
open C13ColourBlockFrontier (booleanView)
open C13BipartiteBlock (StableCap)
open C12ShortCircumference (relation)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem checked : ∀ h : Fin 25, C13TightAnchorReturn.score 2 8 24 h.val≤378 := by
  decide +kernel

theorem excludes {n : Nat} {G : Graph n} {T : Triangular G} (S : Survives T)
    (at49 : n=49) (five : T.a=2) (nineteen : T.route.length=19)
    (avoid : ¬G.ContainsCycle 13) (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount) :
    False := by
  obtain ⟨balance,_,_,_,_,_⟩ :=
    C13SmallCliqueBudget.paid T S.debits S.index S.actual (by omega) avoid
  have markPart : marked T⊆exterior T := Finset.filter_subset _ _
  have lightCount : (light T).card=(exterior T).card-(marked T).card :=
    Finset.card_sdiff_of_subset markPart
  have markFit := Finset.card_le_card markPart
  have cliqueSize : clique T.a=5 := by rw [five];decide
  have width : (exterior T).card=24 := by omega
  have room : 2*(degree T.a-1)≤(exterior T).card := by rw [five,width];decide
  have paid := C13TightAnchorReturn.paid T 8 (by simpa using nineteen.symm) (by omega) room avoid
  have budget : G.edgeCount ≤ C13TightAnchorReturn.score 2 8 24 (marked T).card := by
    rw [←width]
    exact (congrArg (fun a=>C13TightAnchorReturn.score a 8 (exterior T).card (marked T).card) five) ▸ paid
  have num := checked ⟨(marked T).card,by omega⟩
  have exactFloor : C13OddRimBudget.manuscriptFloor n=392 := by rw [at49];decide
  rw [exactFloor] at dense
  change C13TightAnchorReturn.score 2 8 24 (marked T).card≤378 at num
  omega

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
        (B.order=48→(T.a=0→T.route.length≤16) ∧
          (T.a=1→T.route.length≤16) ∧ (T.a=2→T.route.length≤17)) ∧
        (B.order=49→(T.a=1→T.route.length≤18) ∧ (T.a=2→T.route.length≤18)) ∧
        (B.order=48→T.a=0→T.route.length=11→LargeExterior T)) := by
  obtain ⟨c,D,B,mem,lo,floor,two,noCycle,stable,noSix,T,⟨S⟩,at48,at49,out⟩ :=
    C13ColourOrder48TriangleEleven.reduce colour symm avoid
  refine ⟨c,D,B,mem,lo,floor,two,noCycle,stable,noSix,T,⟨S⟩,at48,fun order=>⟨(at49 order).1,?_⟩,out⟩
  intro five
  have bound := (at49 order).2 five
  by_contra! many
  exact excludes S order five (by omega) noCycle floor

#print axioms reduce
end Erdos556External.C13ColourOrder49FiveNineteen
