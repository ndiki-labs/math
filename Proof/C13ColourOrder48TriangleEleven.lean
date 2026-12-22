module
import all C13ColourOrder49TriangleOnly
import all C13Order48TriangleElevenExteriorBlock

/-! In the real colour reduction at order 48, a shortest eleven-edge
return to a maximum triangle has a large non-bipartite exterior block. -/
namespace Erdos556External.C13ColourOrder48TriangleEleven

open RamseyC12
open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13SmallCliqueMarkedBlocks (clique)
open C13SmallCliquePhysicalCut (exterior marked light)
open C13Order43MotifEmbedding (ModeOf)
open C13Order43MotifPaid (support)
open C13SixNearCutBudget (inducedExterior)
open C13Order48TriangleElevenBipartite (loss)
open C13ColourBlockFrontier (booleanView)
open C13BipartiteBlock (StableCap)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

def LargeExterior {n : Nat} {G : Graph n} (T : Triangular G) : Prop :=
  let F := relation (inducedExterior G (exterior T))
  ∃ D : C13PathBlockDecomposition.Blocks F,
    ∃ B∈D.decomposition.blocks, 29≤B.order ∧
      (F.induced B.vertex).IsTwoConnected ∧ ¬(F.induced B.vertex).Bipartite ∧
      206≤(F.induced B.vertex).edgeCount+loss B.order

theorem largeExterior {n : Nat} {G : Graph n} {T : Triangular G} (S : Survives T)
    (at48 : n=48) (tri : T.a=0) (eleven : T.route.length=11)
    (avoid : ¬G.ContainsCycle 13)
    (floor : C13OddRimBudget.manuscriptFloor n≤G.edgeCount) :
    LargeExterior T := by
  classical
  obtain ⟨balance,_,_,_,_,_⟩ :=
    C13SmallCliqueBudget.paid T S.debits S.index S.actual (by omega) avoid
  have markPart : marked T⊆exterior T := Finset.filter_subset _ _
  have lightCount : (light T).card=(exterior T).card-(marked T).card :=
    Finset.card_sdiff_of_subset markPart
  have markCount := Finset.card_le_card markPart
  have cliqueSize : clique T.a=3 := by rw [tri]; decide
  have width : (exterior T).card=33 := by omega
  have exactFloor : C13OddRimBudget.manuscriptFloor n=391 := by rw [at48];decide
  have dense : 391≤G.edgeCount := exactFloor ▸ floor
  have fresh : (exterior T).Nonempty := Finset.card_pos.mp (by omega)
  have core := C13Order47TriangleElevenCoreCheck.actualCap tri eleven avoid fresh
  let v : ModeOf T 0 := ⟨eleven.symm,by rw [tri];decide⟩
  have ledger := C13Order47TriangleElevenLarge.ledger v
  have cash : G.edgeCount ≤ 41+G.edgeCountIn (exterior T).toList+
      ∑ z∈exterior T,(support v z).length := by
    rcases core with small|⟨_,_,large⟩ <;> omega
  exact C13Order48TriangleElevenExteriorBlock.recruit tri eleven width avoid dense cash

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
        (B.order=49→(T.a=1→T.route.length≤18) ∧ (T.a=2→T.route.length≤19)) ∧
        (B.order=48→T.a=0→T.route.length=11→LargeExterior T)) := by
  obtain ⟨c,D,B,mem,lo,floor,two,noCycle,stable,noSix,T,⟨S⟩,at48,at49⟩ :=
    C13ColourOrder49TriangleOnly.reduce colour symm avoid
  exact ⟨c,D,B,mem,lo,floor,two,noCycle,stable,noSix,T,⟨S⟩,at48,at49,
    fun order tri eleven=>largeExterior S order tri eleven noCycle floor⟩

#print axioms reduce
end Erdos556External.C13ColourOrder48TriangleEleven
