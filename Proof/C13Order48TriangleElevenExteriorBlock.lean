module
import all C13Order48TriangleElevenBipartite
import all C13PathBlockDecomposition

/-! The order-48 triangle return of length eleven forces an actual
non-bipartite two-connected block in its exterior. -/
namespace Erdos556External.C13Order48TriangleElevenExteriorBlock

open RamseyC12
open C12ShortCircumference (relation edge_count)
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13SmallCliqueMarkedBlocks (clique)
open C13Order43MotifEmbedding (ModeOf)
open C13Order43MotifPaid (support)
open C13SixNearCutBudget (inducedExterior exteriorEmbedding)
open C13Order48TriangleElevenBipartite (loss markBudget)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem smallRatio : ∀ k : Fin 25, 2≤k.val →
    5*C13SmallCliqueExteriorCaps.cap k.val≤32*(k.val-1) := by decide +kernel

private theorem pairs : ∀ k : Fin 34,
    2*(RamseyC9.edgePairs k.val).length=k.val*(k.val-1) := by decide +kernel

private theorem shortBlockBudget : ∀ k : Fin 28, 25≤k.val →
    C13SmallCliqueExteriorCaps.cap k.val+loss k.val<206 := by decide +kernel

theorem recruit {n : Nat} {G : Graph n} {T : Triangular G}
    (tri : T.a=0) (eleven : T.route.length=11) (width : (exterior T).card=33)
    (avoid : ¬G.ContainsCycle 13) (dense : 391≤G.edgeCount)
    (cash : G.edgeCount≤41+G.edgeCountIn (exterior T).toList+
        ∑ z∈exterior T,(support (⟨eleven.symm,by rw [tri];decide⟩ : ModeOf T 0) z).length) :
    let F := inducedExterior G (exterior T)
    ∃ D : C13PathBlockDecomposition.Blocks (relation F),
      ∃ B∈D.decomposition.blocks, 29≤B.order ∧
        ((relation F).induced B.vertex).IsTwoConnected ∧
        ¬((relation F).induced B.vertex).Bipartite ∧
        206≤((relation F).induced B.vertex).edgeCount+loss B.order := by
  classical
  let W := exterior T
  let F := inducedExterior G W
  let H := relation F
  let tag := exteriorEmbedding W
  let v : ModeOf T 0 := ⟨eleven.symm,by rw [tri];decide⟩
  have stock : W.card=33 := width
  have edgeEq : H.edgeCount=G.edgeCountIn W.toList :=
    (edge_count F).trans ((oldExteriorEdges%) G W)
  have high : 206≤H.edgeCount := edgeEq.symm ▸ (markBudget v width avoid dense cash).2
  obtain ⟨D⟩ := C13PathBlockDecomposition.exists_blocks H
  let L := D.decomposition.blocks
  let E (B : RamseyC9.VertexSubset W.card) : Fin B.order ↪ Fin n :=
    ⟨tag∘B.vertex,tag.injective.comp B.injective⟩
  let S (B : RamseyC9.VertexSubset W.card) := Finset.univ.map (E B)
  let edges (B : RamseyC9.VertexSubset W.card) := (H.induced B.vertex).edgeCount
  let cost (B : RamseyC9.VertexSubset W.card) := B.order-1
  have sizes (B : RamseyC9.VertexSubset W.card) : (S B).card=B.order := by simp [S]
  have inside (B : RamseyC9.VertexSubset W.card) : S B⊆W := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact (W.equivFin.symm (B.vertex i)).property
  have fit (B : RamseyC9.VertexSubset W.card) : B.order≤33 :=
    (sizes B) ▸ (Finset.card_le_card (inside B)).trans_eq stock
  have material (B : RamseyC9.VertexSubset W.card) : edges B=G.edgeCountIn (S B).toList := by
    have same : H.induced B.vertex=relation (G.induced (E B) (E B).injective) := rfl
    unfold edges
    rw [same,edge_count]
    exact ((priorTuran% C13PentagonPartitionBudget Erdos556External.C13PentagonPartitionBudget.induce_eq)
      G (E B)).symm
  have cap (B : RamseyC9.VertexSubset W.card) : edges B≤C13SmallCliqueExteriorCaps.cap B.order := by
    rw [material,←sizes]
    exact C13SmallCliqueExteriorCaps.paid G (S B) ((Finset.card_le_card (inside B)).trans (by omega)) avoid
  have vertexBudget : (L.map cost).sum≤32 := by
    have counted := D.decomposition.vertex_budget
    change (L.map cost).sum≤W.card-1 at counted
    omega
  have sumEdges : (L.map edges).sum=H.edgeCount := D.decomposition.edge_sum.symm
  have existsLarge : ∃ B∈L,25≤B.order := by
    by_contra! all
    have paid := List.sum_le_sum (l:=L) (fun B mem => show 5*edges B≤32*cost B from by
      have h := smallRatio ⟨B.order,all B mem⟩ (D.decomposition.order_ge_two B mem)
      exact (Nat.mul_le_mul_left 5 (cap B)).trans h)
    rw [(priorTuran% C13SixLightCircumference Erdos556External.C13SixLightCircumference.sum_mul),
      (priorTuran% C13SixLightCircumference Erdos556External.C13SixLightCircumference.sum_mul),sumEdges] at paid
    omega
  obtain ⟨B,mem,large⟩ := existsLarge
  obtain ⟨before,after,split⟩ := List.append_of_mem mem
  let tail := before++after
  have remainingCost : (L.map cost).sum = cost B+(tail.map cost).sum := by
    rw [split,show tail=before++after from rfl]
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons]
    omega
  have remainingEdges : H.edgeCount = edges B+(tail.map edges).sum := by
    rw [←sumEdges,split,show tail=before++after from rfl]
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons]
    omega
  let q := 33-B.order
  have spare : (tail.map cost).sum≤q := by dsimp only [cost,q] at *;omega
  have budget := List.sum_le_sum (l:=tail) (fun K memK=>show 2*edges K≤(q+1)*cost K from by
    have pay : cost K≤q :=
      ((priorTuran% C13SixLightCircumference Erdos556External.C13SixLightCircumference.sum_member)
        tail cost memK).trans spare
    have order : K.order≤q+1 := by dsimp only [cost] at pay;omega
    have raw : edges K≤(RamseyC9.edgePairs K.order).length := List.countP_le_length
    have equation := pairs ⟨K.order,by have := fit K;omega⟩
    change 2*(RamseyC9.edgePairs K.order).length=K.order*(K.order-1) at equation
    calc
      2*edges K≤2*(RamseyC9.edgePairs K.order).length := Nat.mul_le_mul_left _ raw
      _=K.order*cost K := equation
      _≤(q+1)*cost K := Nat.mul_le_mul_right _ order)
  rw [(priorTuran% C13SixLightCircumference Erdos556External.C13SixLightCircumference.sum_mul),
    (priorTuran% C13SixLightCircumference Erdos556External.C13SixLightCircumference.sum_mul)] at budget
  have bounded := budget.trans (Nat.mul_le_mul_left (q+1) spare)
  have lossEq : loss B.order=q*(q+1)/2 := by
    unfold loss q
    rw [show 34-B.order=33-B.order+1 by have := fit B;omega]
  have lost : H.edgeCount≤edges B+loss B.order := by
    rw [lossEq,Nat.mul_comm q (q+1)]
    omega
  have blockOrder : 28≤B.order := by
    by_contra! small
    have capShort := shortBlockBudget ⟨B.order,small⟩ large
    have e := cap B
    change C13SmallCliqueExteriorCaps.cap B.order+loss B.order<206 at capShort
    omega
  have two := (D.decomposition.connected B mem).resolve_left (by omega)
  have nonBip : ¬(H.induced B.vertex).Bipartite := by
    intro bip
    have payLoss : G.edgeCountIn W.toList≤G.edgeCountIn (S B).toList+loss (S B).card := by
      rwa [sizes,←material,←edgeEq]
    have covers (i : Fin (S B).card) : ∃ j, E B j=exteriorEmbedding (S B) i := by
      have within := (oldExteriorMem%) (S B) i
      obtain ⟨j,_,eq⟩ := Finset.mem_map.mp within
      exact ⟨j,eq⟩
    let f (i : Fin (S B).card) := Classical.choose (covers i)
    have physical (i : Fin (S B).card) : E B (f i)=exteriorEmbedding (S B) i :=
      Classical.choose_spec (covers i)
    obtain ⟨part,proper⟩ := bip
    have bipartition : (relation (inducedExterior G (S B))).Bipartite := by
      refine ⟨part∘f,?_⟩
      intro i j edge
      apply proper (f i) (f j)
      change G.adj (E B (f i)) (E B (f j))=true
      rw [physical,physical]
      exact edge
    exact C13Order48TriangleElevenBipartite.excludes_large_part tri eleven width avoid dense cash
      (S B) (inside B) (by rwa [sizes]) payLoss bipartition
  have nextOrder : 29≤B.order := by
    by_contra! low
    have at28 : B.order=28 := by omega
    let J := G.induced (E B) (E B).injective
    have same : relation J=H.induced B.vertex := rfl
    have free : ¬J.ContainsCycle 13 := by
      rintro ⟨u,inj,adj⟩
      exact avoid ⟨E B∘u,(E B).injective.comp inj,adj⟩
    have noSeven : C13SixLightCircumference.NoSeven (relation J) := by
      rintro ⟨f,complete⟩
      have maxTriangle := T.maximal
      rw [show clique T.a=3 by rw [tri];decide] at maxTriangle
      let take : Fin 4 ↪ Fin 7 := ⟨Fin.castLE (by decide),Fin.castLE_injective _⟩
      exact maxTriangle ⟨(take.trans f).trans (E B),
        fun i j ne=>complete (take i) (take j) (fun h=>ne (take.injective h))⟩
    have upper := C13SixLightCircumference.nonBipartite J (by omega) (by omega)
      noSeven (same ▸ nonBip : ¬(relation J).Bipartite) free
    have eqEdges : J.edgeCount=edges B := (edge_count J).symm.trans (congrArg _ same)
    rw [eqEdges,at28,show C13SixLightCircumference.cap 28=183 by decide +kernel] at upper
    have exactLoss : loss B.order=15 := by rw [at28];decide
    omega
  exact ⟨D,B,mem,nextOrder,two,nonBip,high.trans lost⟩

#print axioms recruit
end Erdos556External.C13Order48TriangleElevenExteriorBlock
