module
import all C13Order47TriangleElevenExteriorTriangle
import all C13PathBlockDecomposition

/-! At the short-core density the exterior cannot split at a cut vertex.
Its full-sized block is recruited by the actual block-decomposition theorem. -/
namespace Erdos556External.C13Order47TriangleElevenExteriorBlock

open RamseyC12
open C12ShortCircumference (relation edge_count)
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13Order43MotifEmbedding (ModeOf)
open C13Order43MotifPaid (support)
open C13SixNearCutBudget (inducedExterior exteriorEmbedding)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def allowance (m : Nat) : Nat :=
  if 25≤m then C13Order47TriangleElevenDense.threshold m-1 else C13SmallCliqueExteriorCaps.cap m

private theorem table : ∀ m : Fin 32, 2≤m.val → m.val≤30 →
    3*allowance m.val≤22*(m.val-1) := by decide +kernel

theorem fullBlock {n : Nat} {G : Graph n} {T : Triangular G} (tri : T.a=0)
    (eleven : T.route.length=11) (width : (exterior T).card=32)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount)
    (cash : G.edgeCount≤28+G.edgeCountIn (exterior T).toList+
        (∑ z∈exterior T,(support (⟨eleven.symm,by rw [tri];decide⟩ : ModeOf T 0) z).length)) :
    let F := inducedExterior G (exterior T)
    ∃ D : C13PathBlockDecomposition.Blocks (relation F),
      ∃ B∈D.decomposition.blocks, B.order=32 ∧ ((relation F).induced B.vertex).IsTwoConnected := by
  classical
  let W := exterior T
  let F := inducedExterior G W
  let H := relation F
  let tag := exteriorEmbedding W
  have wSize : W.card=32 := width
  have high : 231≤H.edgeCount := by
    have facts := C13Order47TriangleElevenSmall.structureOf tri eleven width avoid dense cash
    rw [show H.edgeCount=F.edgeCount from edge_count F,
      show F.edgeCount=G.edgeCountIn W.toList from (oldExteriorEdges%) G W]
    exact facts.1
  obtain ⟨D⟩ := C13PathBlockDecomposition.exists_blocks H
  let L := D.decomposition.blocks
  let cost (B : RamseyC9.VertexSubset W.card) := B.order-1
  let edges (B : RamseyC9.VertexSubset W.card) := (H.induced B.vertex).edgeCount
  have vertexBudget : (L.map cost).sum≤31 := by
    have counted := D.decomposition.vertex_budget
    change (L.map cost).sum≤W.card-1 at counted
    simpa [wSize] using counted
  have edgesSum : (L.map edges).sum=H.edgeCount := D.decomposition.edge_sum.symm
  have fit (B : RamseyC9.VertexSubset W.card) : B.order≤32 := by
    have u : B.order≤W.card := by simpa using Fintype.card_le_of_injective B.vertex B.injective
    omega
  have capBlock (B : RamseyC9.VertexSubset W.card) : edges B≤allowance B.order := by
    let E : Fin B.order ↪ Fin n := ⟨tag ∘ B.vertex,tag.injective.comp B.injective⟩
    let S := Finset.univ.map E
    have sz : S.card=B.order := by simp [S]
    have inside : S⊆W := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
      exact (W.equivFin.symm (B.vertex i)).property
    have eq : edges B=G.edgeCountIn S.toList := by
      have same : H.induced B.vertex=relation (G.induced E E.injective) := by
        rfl
      unfold edges
      rw [same,edge_count]
      exact ((priorTuran% C13PentagonPartitionBudget Erdos556External.C13PentagonPartitionBudget.induce_eq) G E).symm
    rw [eq,←sz]
    unfold allowance
    split
    · rename_i room
      have bound := C13Order47TriangleElevenDense.hereditary tri eleven width avoid dense cash S inside room
      omega
    exact C13SmallCliqueExteriorCaps.paid G S (by omega) avoid
  suffices full : ∃ B∈L,B.order=32 by
    obtain ⟨B,mem,ord⟩ := full
    have two := (D.decomposition.connected B mem).resolve_left (by omega)
    exact ⟨D,B,mem,ord,two⟩
  by_contra! small
  by_cases largest : ∃ B∈L,B.order=31
  · obtain ⟨B,mem,bOrder⟩ := largest
    obtain ⟨left,right,eq⟩ := List.append_of_mem mem
    have sc : (L.map cost).sum=(left.map cost).sum+cost B+(right.map cost).sum := by
      rw [eq,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
      omega
    have se : (L.map edges).sum=(left.map edges).sum+edges B+(right.map edges).sum := by
      rw [eq,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
      omega
    have bCost : cost B=30 := by unfold cost;omega
    have bEdge := capBlock B
    rw [bOrder,show allowance 31=226 by decide +kernel] at bEdge
    have account (L' : List (RamseyC9.VertexSubset W.card)) (stock : (L'.map cost).sum≤1)
        (members : ∀ X∈L',X∈L) : (L'.map edges).sum≤(L'.map cost).sum := by
      apply List.sum_le_sum
      intro X hx
      have costSmall : cost X≤1 := by
        have le := (priorTuran% C13SixLightCircumference Erdos556External.C13SixLightCircumference.sum_member) L' cost hx
        omega
      have orderMin := D.decomposition.order_ge_two X (members X hx)
      have orderTwo : X.order=2 := by unfold cost at costSmall;omega
      have b := capBlock X
      rw [orderTwo,show allowance 2=1 by decide +kernel] at b
      exact b.trans (by unfold cost;omega)
    have l := account left (by omega) (fun X m=>eq ▸ List.mem_append_left _ m)
    have r := account right (by omega) (fun X m=>eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ m))
    omega
  push Not at largest
  have tally := List.sum_le_sum (l:=L) (fun B mem=>show 3*edges B≤22*cost B from by
    have room : B.order≤30 := by have := small B mem;have := largest B mem;have := fit B;omega
    have low := D.decomposition.order_ge_two B mem
    exact (Nat.mul_le_mul_left 3 (capBlock B)).trans (table ⟨B.order,by omega⟩ low room))
  rw [(priorTuran% C13SixLightCircumference Erdos556External.C13SixLightCircumference.sum_mul),
    (priorTuran% C13SixLightCircumference Erdos556External.C13SixLightCircumference.sum_mul)] at tally
  omega

#print axioms fullBlock
end Erdos556External.C13Order47TriangleElevenExteriorBlock
