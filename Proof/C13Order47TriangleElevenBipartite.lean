module
import all C13Order47TriangleElevenDense

/-! A bipartite exterior of the eleven-edge short-core return cannot
reach 231 edges. The shore calculation uses the actual induced graph. -/
namespace Erdos556External.C13Order47TriangleElevenBipartite

open RamseyC12 C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13SmallCliqueMarkedBlocks (clique)
open C13Order43MotifEmbedding (ModeOf embedding)
open C13Order43MotifPaid (support)
open C13SixGoodCut (kept totalDefect)
open C13SixNearCutBudget (inducedExterior exteriorEmbedding)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed symmetric)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem shores : ∀ a : Fin 33,a.val≤32 → 231≤a.val*(32-a.val) →
    11≤a.val ∧ 11≤32-a.val ∧
    6≤a.val-(a.val*(32-a.val)-231)/4 ∧
    6≤32-a.val-(a.val*(32-a.val)-231)/4 ∧ a.val*(32-a.val)≤256 := by
  decide +kernel

theorem excludes {n : Nat} {G : Graph n} {T : Triangular G} (tri : T.a=0)
    (eleven : T.route.length=11) (width : (exterior T).card=32)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount)
    (cash : G.edgeCount≤28+G.edgeCountIn (exterior T).toList+
        (∑ z∈exterior T,(support (⟨eleven.symm,by rw [tri];decide⟩ : ModeOf T 0) z).length))
    (bip : (relation (inducedExterior G (exterior T))).Bipartite)
    (high : 231≤G.edgeCountIn (exterior T).toList) : False := by
  classical
  let W := exterior T
  let e := G.edgeCountIn W.toList
  let v : ModeOf T 0 := ⟨eleven.symm,by rw [tri];decide⟩
  let fee (z : Fin n) := (support v z).length
  change 231≤e at high
  obtain ⟨A,B,apart,coverW,qa,qb⟩ := (oldExteriorSplit%) G W bip
  have counted := (denseThirtyCross%) G apart coverW qa qb
  have sizes := Finset.card_union_of_disjoint apart
  rw [coverW] at sizes
  change W.card=32 at width
  have product : e≤A.card*B.card := by
    change G.edgeCountIn W.toList≤_
    rw [counted,directed_rows]
    have cap := Finset.sum_le_sum (s:=A) (fun z _=>
      Finset.card_le_card (Finset.filter_subset (fun y=>G.adj z y=true) B))
    simpa [row] using cap
  have bSize : 32-A.card=B.card := by omega
  obtain ⟨aFar,bFar,aRoom,bRoom,cap⟩ := shores ⟨A.card,by omega⟩ (by change A.card≤32;omega)
    (by change 231≤A.card*(32-A.card);rw [bSize];exact high.trans product)
  change 11≤A.card at aFar
  change 11≤32-A.card at bFar
  change 6≤A.card-(A.card*(32-A.card)-231)/4 at aRoom
  change 6≤32-A.card-(A.card*(32-A.card)-231)/4 at bRoom
  change A.card*(32-A.card)≤256 at cap
  rw [bSize] at bFar aRoom bRoom cap
  have dA : totalDefect G A B=A.card*B.card-e := by unfold totalDefect;rw [←counted]
  have dB : totalDefect G B A=A.card*B.card-e := by
    rw [totalDefect,symmetric G B A,←counted,Nat.mul_comm B.card]
  let U := kept G A B 3
  let V := kept G B A 3
  have uStock := C13SixGoodCut.size G A B 3
  have vStock := C13SixGoodCut.size G B A 3
  rw [dA] at uStock
  rw [dB] at vStock
  change A.card-(A.card*B.card-e)/4≤U.card at uStock
  change B.card-(A.card*B.card-e)/4≤V.card at vStock
  have difference := Nat.div_le_div_right (Nat.sub_le_sub_left high (A.card*B.card)) (c:=4)
  have roomU : 6≤U.card := by omega
  have roomV : 6≤V.card := by omega
  have uSubset : U⊆A := Finset.filter_subset _ _
  have vSubset : V⊆B := Finset.filter_subset _ _
  have cApart : Disjoint U V := apart.mono uSubset vSubset
  let C := U∪V
  let R := W\C
  have sub : C⊆W := coverW ▸ Finset.union_subset_union uSubset vSubset
  have cardC : C.card=U.card+V.card := Finset.card_union_of_disjoint cApart
  have cardR : R.card=W.card-C.card := Finset.card_sdiff_of_subset sub
  have dirty : R.card≤2*((A.card*B.card-e)/4) := by omega
  have top (z : Fin n) (hz : z∈W) : fee z≤6 := C13Order43MotifPaid.row_le v hz avoid
  have topU : ∀ z∈U,fee z≤6 := fun z hz=>top z (sub (Finset.mem_union_left V hz))
  have topV : ∀ z∈V,fee z≤6 := fun z hz=>top z (sub (Finset.mem_union_right U hz))
  have rows : A∪B⊆exterior T := coverW.symm ▸ Finset.Subset.rfl
  have reverse : B∪A⊆exterior T := Finset.union_comm A B ▸ rows
  have aFee := (priorTuran% C13Order47TriangleElevenDense Erdos556External.C13Order47TriangleElevenDense.shore) U fee topU
    (by
      intro x y hx hy ne fx fy
      exact ne (Finset.card_le_one.mp ((priorTuran% C13Order47TriangleElevenDense Erdos556External.C13Order47TriangleElevenDense.atMostOne) v avoid apart rows 3 roomU (by omega))
        _ (Finset.mem_filter.mpr ⟨hx,fx⟩) _ (Finset.mem_filter.mpr ⟨hy,fy⟩)))
  have bFee := (priorTuran% C13Order47TriangleElevenDense Erdos556External.C13Order47TriangleElevenDense.shore) V fee topV
    (by
      intro x y hx hy ne fx fy
      exact ne (Finset.card_le_one.mp ((priorTuran% C13Order47TriangleElevenDense Erdos556External.C13Order47TriangleElevenDense.atMostOne) v avoid apart.symm reverse 3 roomV (by omega))
        _ (Finset.mem_filter.mpr ⟨hx,fx⟩) _ (Finset.mem_filter.mpr ⟨hy,fy⟩)))
  have cFee := Finset.sum_union (f:=fee) cApart
  change (∑ z∈C,fee z)=(∑ z∈U,fee z)+(∑ z∈V,fee z) at cFee
  have rFee := Finset.sum_le_sum (s:=R) (fun z hz=>top z (Finset.sdiff_subset hz))
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at rFee
  change (∑ z∈R,fee z)≤R.card*6 at rFee
  have cR : Disjoint C R := Finset.disjoint_left.mpr (fun _ hx hy=>(Finset.mem_sdiff.mp hy).2 hx)
  have whole := Finset.sum_union (f:=fee) cR
  rw [show C∪R=W from Finset.union_sdiff_of_subset sub] at whole
  change (∑ z∈W,fee z)=(∑ z∈C,fee z)+(∑ z∈R,fee z) at whole
  have pay : (∑ z∈W,fee z)≤2*W.card+8+4*R.card := by
    have cSize := Finset.card_le_card sub
    clear * - aFee bFee cFee rFee whole cardC cardR cSize
    omega
  change G.edgeCount≤28+e+(∑ z∈W,fee z) at cash
  have mul := Nat.div_mul_le_self (A.card*B.card-e) 4
  clear * - dense high width cash pay dirty product cap mul
  omega

#print axioms excludes
end Erdos556External.C13Order47TriangleElevenBipartite
