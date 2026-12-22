module
import all C13ColourTerminalEars
import all C13ExteriorTwentyNine

/-! The actual block at order 48 in the eleven-edge triangular case
has a non-bipartite exterior block of order at least thirty. -/
namespace Erdos556External.C13ColourExteriorThirty

open RamseyC12
open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13ColourOrder48TriangleEleven (LargeExterior)
open C13SixNearCutBudget (inducedExterior exteriorEmbedding)
open C13SmallCliquePhysicalCut (exterior)
open C13Order48TriangleElevenBipartite (loss)
open C13ColourBlockFrontier (booleanView)
open C13BipartiteBlock (StableCap)
open C12ShortCircumference (relation edge_count)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 0

def ExteriorAtLeastThirty {n : Nat} {G : Graph n} (T : Triangular G) : Prop :=
  let F := relation (inducedExterior G (exterior T))
  ∃ D : C13PathBlockDecomposition.Blocks F,
    ∃ B∈D.decomposition.blocks, 30≤B.order ∧
      (F.induced B.vertex).IsTwoConnected ∧ ¬(F.induced B.vertex).Bipartite ∧
      206≤(F.induced B.vertex).edgeCount+loss B.order

theorem larger {n : Nat} {G : Graph n} {T : Triangular G}
    (avoid : ¬G.ContainsCycle 13) (noSix : ¬∃ f : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (f i) (f j)=true)
    (old : LargeExterior T) : ExteriorAtLeastThirty T := by
  classical
  obtain ⟨D,B,mem,large,two,nonBip,stock⟩ := old
  refine ⟨D,B,mem,?_,two,nonBip,stock⟩
  by_contra! small
  have bOrder : B.order=29 := by omega
  let F := relation (inducedExterior G (exterior T))
  let E : Fin B.order ↪ Fin n := (⟨B.vertex,B.injective⟩ : Fin B.order ↪ Fin (exterior T).card).trans
    (exteriorEmbedding (exterior T))
  let S := Finset.univ.map E
  have sOrder : S.card=B.order := by simp [S]
  let J := G.induced E E.injective
  have same : relation J=F.induced B.vertex := rfl
  have paid : (F.induced B.vertex).edgeCount=G.edgeCountIn S.toList := by
    rw [←same,edge_count]
    exact ((priorTuran% C13PentagonPartitionBudget Erdos556External.C13PentagonPartitionBudget.induce_eq)
      G E).symm
  change 206≤(F.induced B.vertex).edgeCount+loss B.order at stock
  rw [paid,bOrder,show loss 29=10 by decide] at stock
  have noSeven : C13DenseRemainderDeletion.NoSeven G := by
    rintro ⟨f,edges⟩
    let small : Fin 6 ↪ Fin 7 := ⟨Fin.castSucc,Fin.castSucc_injective _⟩
    exact noSix ⟨small.trans f,fun i j hij=>edges (small i) (small j) (fun h=>hij (small.injective h))⟩
  obtain ⟨colour,proper⟩ := C13ExteriorTwentyNine.bipartite G S (sOrder.trans bOrder) (by omega) avoid noSeven
  let relate (i : Fin B.order) := S.equivFin ⟨E i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have realizes (i : Fin B.order) : exteriorEmbedding S (relate i)=E i := by
    change (S.equivFin.symm (S.equivFin ⟨E i,_⟩)).val=E i
    rw [Equiv.symm_apply_apply]
  apply nonBip
  refine ⟨colour∘relate,?_⟩
  intro i j edge
  apply proper
  change G.adj (exteriorEmbedding S (relate i)) (exteriorEmbedding S (relate j))=true
  rw [realizes,realizes]
  exact edge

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
        (B.order=48→T.a=0→T.route.length=11→ExteriorAtLeastThirty T)) := by
  obtain ⟨c,D,B,mem,lo,floor,two,noCycle,stable,noSix,T,S,at48,at49,out⟩ :=
    C13ColourTerminalEars.reduce colour symm avoid
  exact ⟨c,D,B,mem,lo,floor,two,noCycle,stable,noSix,T,S,at48,at49,
    fun order tri eleven=>larger noCycle noSix (out order tri eleven)⟩

#print axioms reduce
end Erdos556External.C13ColourExteriorThirty
