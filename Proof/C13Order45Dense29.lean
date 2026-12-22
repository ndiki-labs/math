module
import all C13Order44CleanFee

/-! Christian Hissibini, private. In the dense 29-vertex exterior,
the true bipartite cut pays for the marked rows. -/
namespace Erdos556External.C13Order45Dense29

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked)
open C13SmallCliqueMarkedBlocks (clique)
open C13SmallCliqueChordCap (pathSet)
open C13SixNearCutBudget (inducedExterior exteriorEmbedding)
open C13SixGoodCut (kept totalDefect)
open C13Order44DenseCut (DenseParts atMostOneMarked)
open C13CliqueNineShortBudget (cliqueSet)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed symmetric)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

private theorem table : ∀ a : Fin 30,a.val≤29 →
    198≤a.val*(29-a.val) →
    11≤a.val ∧ 11≤29-a.val ∧
    6≤a.val-(a.val*(29-a.val)-198)/2 ∧
    6≤29-a.val-(a.val*(29-a.val)-198)/2 := by decide +kernel

private theorem recruit {n : Nat} (G : Graph n) (W : Finset (Fin n))
    (width : W.card=29)
    (avoid : ¬G.ContainsCycle 13)
    (noSix : ¬∃ z : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (z i) (z j)=true)
    (dense : 198≤G.edgeCountIn W.toList) : Nonempty (DenseParts G W) := by
  classical
  let e := G.edgeCountIn W.toList
  let F := inducedExterior G W
  let tag := exteriorEmbedding W
  have exact : F.edgeCount=e := (oldExteriorEdges%) G W
  have bip : (relation F).Bipartite := by
    by_contra odd
    have small : C13SixLightCircumference.NoSeven (relation F) := by
      rintro ⟨f,edges⟩
      let clip : Fin 6 ↪ Fin 7 := ⟨Fin.castSucc,Fin.castSucc_injective _⟩
      exact noSix ⟨(clip.trans f).trans tag,fun i j ne=>edges (clip i) (clip j) (fun eq=>ne (clip.injective eq))⟩
    have free : ¬F.ContainsCycle 13 := by
      rintro ⟨f,once,edges⟩
      exact avoid ⟨tag∘f,tag.injective.comp once,edges⟩
    have cap := C13SixLightCircumference.nonBipartite F (by omega) (by omega) small odd free
    rw [exact,width] at cap
    change e ≤ 197 at cap
    change 198≤e at dense
    omega
  obtain ⟨A,B,apart,cover,qa,qb⟩ := (oldExteriorSplit%) G W bip
  have counted := (denseThirtyCross%) G apart cover qa qb
  have sizes := Finset.card_union_of_disjoint apart
  rw [cover,width] at sizes
  have product : e≤A.card*B.card := by
    change G.edgeCountIn W.toList≤_
    rw [counted,directed_rows]
    have paid := Finset.sum_le_sum (s:=A) (fun z _=>
      Finset.card_le_card (Finset.filter_subset (fun y=>G.adj z y=true) B))
    simpa [row] using paid
  let idx : Fin 30 := ⟨A.card,by omega⟩
  have best : 198 ≤ idx.val*(29-idx.val) := by
    change 198≤A.card*(29-A.card)
    rw [show 29-A.card=B.card by omega]
    exact dense.trans product
  obtain ⟨aMin,bMin,aSlot,bSlot⟩ := table idx (by change A.card≤29;omega) best
  change 11≤A.card at aMin
  change 11≤29-A.card at bMin
  change 6≤A.card-(A.card*(29-A.card)-198)/2 at aSlot
  change 6≤29-A.card-(A.card*(29-A.card)-198)/2 at bSlot
  rw [show 29-A.card=B.card by omega] at bMin aSlot bSlot
  have dA : totalDefect G A B=A.card*B.card-e := by unfold totalDefect;rw [←counted]
  have dB : totalDefect G B A=A.card*B.card-e := by
    rw [totalDefect,symmetric G B A,←counted,Nat.mul_comm B.card]
  have aClean := C13SixGoodCut.size G A B 1
  have bClean := C13SixGoodCut.size G B A 1
  rw [dA] at aClean
  rw [dB] at bClean
  change A.card-(A.card*B.card-e)/2≤(kept G A B 1).card at aClean
  change B.card-(A.card*B.card-e)/2≤(kept G B A 1).card at bClean
  refine ⟨⟨A,B,apart,cover,product,aMin,bMin,?_,?_,dA,dB⟩⟩
  · have small := Nat.div_le_div_right (Nat.sub_le_sub_left dense (A.card*B.card)) (c:=2)
    omega
  have small := Nat.div_le_div_right (Nat.sub_le_sub_left dense (A.card*B.card)) (c:=2)
  omega


theorem markCost {n : Nat} {G : Graph n} (T : Triangular G)
    (width : (exterior T).card=29) (avoid : ¬G.ContainsCycle 13)
    (dense : 198≤G.edgeCountIn (exterior T).toList) :
    G.edgeCountIn (exterior T).toList+(marked T).card≤212 := by
  classical
  let W := exterior T
  let M := marked T
  have noSix (six : ∃ z : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (z i) (z j)=true) : False := by
    obtain ⟨F,links⟩ := six
    have size : clique T.a+1≤6 := by unfold clique;have := T.a.isLt;omega
    let smaller : Fin (clique T.a+1) ↪ Fin 6 := ⟨Fin.castLE size,Fin.castLE_injective size⟩
    exact T.maximal ⟨smaller.trans F,fun i j ne=>links _ _ (fun eq=>ne (smaller.injective eq))⟩
  obtain ⟨D⟩ := recruit G W width avoid noSix dense
  let U := kept G D.A D.B 1
  let V := kept G D.B D.A 1
  let C := C13Order44CleanFee.clean D
  have uSub : U⊆D.A := Finset.filter_subset _ _
  have vSub : V⊆D.B := Finset.filter_subset _ _
  have cSub : C⊆W := D.cover ▸ Finset.union_subset_union uSub vSub
  have left := atMostOneMarked T avoid D.apart D.cover D.cleanA D.balanceB
  have right := atMostOneMarked T avoid D.apart.symm
    (by rw [Finset.union_comm];exact D.cover) D.cleanB D.balanceA
  have cleanMarked : (M∩C).card≤2 := by
    change (M∩(U∪V)).card≤2
    rw [Finset.inter_union_distrib_left]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add left right)
  have split : (M∩C)∪(M∩(W \ C))=M := by
    rw [←Finset.inter_union_distrib_left,Finset.union_sdiff_of_subset cSub]
    exact Finset.inter_eq_left.mpr (Finset.filter_subset _ _)
  have mBound := Finset.card_union_le (M∩C) (M∩(W \ C))
  rw [split] at mBound
  have mDirty := Finset.card_le_card (Finset.inter_subset_right : M∩(W \ C)⊆W \ C)
  have dirt := C13Order44CleanFee.dirtyCap D
  have sizes := Finset.card_union_of_disjoint D.apart
  rw [D.cover,width] at sizes
  have pairCheck : ∀ a : Fin 30,a.val*(29-a.val)≤210 := by decide +kernel
  have pair := pairCheck ⟨D.A.card,by omega⟩
  change D.A.card*(29-D.A.card)≤210 at pair
  rw [show 29-D.A.card=D.B.card by omega] at pair
  change G.edgeCountIn W.toList+M.card≤212
  change (W \ C).card≤2*((D.A.card*D.B.card-G.edgeCountIn W.toList)/2) at dirt
  have enough := D.product
  omega

#print axioms markCost
end Erdos556External.C13Order45Dense29
