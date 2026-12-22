module
import all C13Order44CleanFee

/-! Christian Hissibini, private. On twenty-eight exterior vertices,
the exterior is bipartite above the nonbipartite bound. -/
namespace Erdos556External.C13Order47Dense28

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

private theorem table : ∀ a : Fin 29,a.val≤28 →
    184≤a.val*(28-a.val) →
    11≤a.val ∧ 11≤28-a.val ∧
    6≤a.val-(a.val*(28-a.val)-184)/2 ∧
    6≤28-a.val-(a.val*(28-a.val)-184)/2 := by decide +kernel

theorem recruit {n : Nat} (G : Graph n) (W : Finset (Fin n))
    (width : W.card=28)
    (avoid : ¬G.ContainsCycle 13)
    (noSix : ¬∃ z : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (z i) (z j)=true)
    (dense : 184≤G.edgeCountIn W.toList) : Nonempty (DenseParts G W) := by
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
    change e ≤ 183 at cap
    change 184≤e at dense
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
  let idx : Fin 29 := ⟨A.card,by omega⟩
  have best : 184 ≤ idx.val*(28-idx.val) := by
    change 184≤A.card*(28-A.card)
    rw [show 28-A.card=B.card by omega]
    exact dense.trans product
  obtain ⟨aMin,bMin,aSlot,bSlot⟩ := table idx (by change A.card≤28;omega) best
  change 11≤A.card at aMin
  change 11≤28-A.card at bMin
  change 6≤A.card-(A.card*(28-A.card)-184)/2 at aSlot
  change 6≤28-A.card-(A.card*(28-A.card)-184)/2 at bSlot
  rw [show 28-A.card=B.card by omega] at bMin aSlot bSlot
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


#print axioms recruit
end Erdos556External.C13Order47Dense28
