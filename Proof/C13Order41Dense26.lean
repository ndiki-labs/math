module
import all C13SmallCliqueDenseRows

/-! Christian Hissibini, private. The 26-vertex bipartite exterior of the
triangle with an 11-edge return has enough clean rows to pay its attachments. -/
namespace Erdos556External.C13Order41Dense26

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13SmallCliqueMarkedBlocks (clique)
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked)
open C13SmallCliqueChordCap (pathSet)
open C13SixNearCutBudget (inducedExterior exteriorEmbedding)
open C13SixGoodCut (kept totalDefect)
open C13CliqueNineShortBudget (cliqueSet)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed symmetric)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

open C13SmallCliqueDenseRows (fixed)
private theorem valid : ∀ a b : Fin 27,a.val+b.val=26→∀ e : Fin 170,
    157<e.val→e.val≤a.val*b.val →
    6≤a.val-(a.val*b.val-e.val)/2 ∧ 6≤b.val-(a.val*b.val-e.val)/2 ∧
    6≤a.val ∧ 6≤b.val ∧ a.val*b.val≤169 := by decide +kernel

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (hA : T.a=0)
    (p : T.route.length=11) (width : (exterior T).card=26)
    (avoid : ¬G.ContainsCycle 13) (noSix : ¬∃ z : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (z i) (z j)=true)
    (dense : C13SixLightCircumference.cap 26<G.edgeCountIn (exterior T).toList) : G.edgeCount≤353 := by
  classical
  let W := exterior T
  let H := marked T
  let P := pathSet T
  let K := cliqueSet T.vertices
  let e := G.edgeCountIn W.toList
  let F := inducedExterior G W
  let tag := exteriorEmbedding W
  change W.card=26 at width
  have brief : T.route.length≤20 := by omega
  have threshold : C13SixLightCircumference.cap 26=157 := by decide +kernel
  have rich : 157<e := threshold ▸ dense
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
    rw [exact] at cap
    change e≤C13SixLightCircumference.cap W.card at cap
    rw [width] at cap
    exact (Nat.not_lt_of_ge cap) dense
  obtain ⟨A,B,apart,cover,qa,qb⟩ := (oldExteriorSplit%) G W bip
  have counted := (denseThirtyCross%) G apart cover qa qb
  have sizes := Finset.card_union_of_disjoint apart
  rw [cover] at sizes
  have capE : e ≤ A.card*B.card := by
    change G.edgeCountIn W.toList ≤ _
    rw [counted,directed_rows]
    have sum := Finset.sum_le_sum (s:=A) (fun x _=>Finset.card_le_card
      (Finset.filter_subset (fun y=>G.adj x y=true) B))
    simpa [row] using sum
  have fit : e < 170 := by
    have upper := C13SmallCliqueExteriorCaps.paid G W (by omega) avoid
    change e≤C13SmallCliqueExteriorCaps.cap W.card at upper
    rw [width] at upper
    have max : C13SmallCliqueExteriorCaps.cap 26=169 := by decide +kernel
    omega
  have rangeA : A.card < 27 := by omega
  have rangeB : B.card < 27 := by omega
  obtain ⟨cleanA,cleanB,aMin,bMin,area⟩ := valid ⟨A.card,rangeA⟩ ⟨B.card,rangeB⟩ (by change A.card+B.card=26;omega) ⟨e,fit⟩ rich capE
  let debt := (A.card*B.card-e)/2
  change 6≤A.card-debt at cleanA
  change 6≤B.card-debt at cleanB
  change 6≤A.card at aMin
  change 6≤B.card at bMin
  change A.card*B.card≤169 at area
  let U := kept G A B 1
  let V := kept G B A 1
  let S := U∪V
  let R := W\S
  have uSub : U⊆A := Finset.filter_subset _ _
  have vSub : V⊆B := Finset.filter_subset _ _
  have sSub : S⊆W := cover ▸ Finset.union_subset_union uSub vSub
  have dA : totalDefect G A B=A.card*B.card-e := by unfold totalDefect;rw [←counted]
  have dB : totalDefect G B A=A.card*B.card-e := by rw [totalDefect,symmetric G B A,←counted,Nat.mul_comm B.card]
  have aClean := C13SixGoodCut.size G A B 1
  have bClean := C13SixGoodCut.size G B A 1
  rw [dA] at aClean
  rw [dB] at bClean
  change A.card-debt ≤ U.card at aClean
  change B.card-debt ≤ V.card at bClean
  have uv : Disjoint U V := apart.mono uSub vSub
  have sCount : S.card=U.card+V.card := Finset.card_union_of_disjoint uv
  have sMin : W.card-2*debt ≤ S.card := by omega
  have rCount : R.card=W.card-S.card := Finset.card_sdiff_of_subset sSub
  have rMax : R.card ≤ 2*debt := by omega
  have hr : Disjoint S R := Finset.disjoint_left.mpr (fun _ s r=>(Finset.mem_sdiff.mp r).2 s)
  have sr : S∪R=W := Finset.union_sdiff_of_subset sSub
  have cu := C13SmallCliquePairedRows.paid brief apart (cover ▸ Finset.Subset.refl W) 1
    (by change 5≤U.card;omega) (by change 4≤B.card-2;omega)
  have cv := C13SmallCliquePairedRows.paid brief apart.symm
    (by rw [Finset.union_comm,cover]) 1 (by change 5≤V.card;omega) (by change 4≤A.card-2;omega)
  change (∑ z∈U,(row G P z).card)≤3*U.card+3 at cu
  change (∑ z∈V,(row G P z).card)≤3*V.card+3 at cv
  have routeS : directed G S P≤3*S.card+6 := by
    rw [directed_rows,Finset.sum_union uv,sCount]
    exact (Nat.add_le_add cu cv).trans_eq (by omega)
  have anchor (z : Fin n) (hz : z∈W) : (row G K z).card≤2 := by
    rw [(earOld% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.anchorCount)]
    have bound := (earOld% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
      G T.vertices T.complete T.maximal
      ((earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) hz)
    simpa [hA,clique] using bound
  have anchorS : directed G S K≤2*S.card := by
    rw [directed_rows]
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s:=S) (fun z hz=>anchor z (sSub hz))
  have outerR : directed G R K+directed G R P≤6*R.card := by
    rw [directed_rows,directed_rows,←Finset.sum_add_distrib]
    have point (z : Fin n) (hz : z∈R) : (row G K z).card+(row G P z).card≤6 := by
      have hzW := (Finset.mem_sdiff.mp hz).1
      have k := anchor z hzW
      rw [(earOld% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.anchorCount)] at k ⊢
      rw [(earOld% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.slotCount)]
      by_cases many : 2≤(attachments G T.vertices z).card
      · have m : z∈marked T := Finset.mem_filter.mpr ⟨hzW,many⟩
        have p := C13SmallCliqueRowBounds.marked_row T (by omega) m
        omega
      by_cases active : 0<(attachments G T.vertices z).card
      · have p := C13SmallCliqueRowBounds.attached_row T (by omega) hzW active
        omega
      have p := C13SmallCliqueRowBounds.any T (by omega) hzW
      omega
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s:=R) point
  have pay : directed G W K+directed G W P+S.card≤6*W.card+6 := by
    have split (D : Finset (Fin n)) : directed G W D=directed G S D+directed G R D := by
      rw [directed_rows,←sr,Finset.sum_union hr,←directed_rows,←directed_rows]
    rw [split K,split P]
    have capacity := Finset.card_le_card sSub
    omega
  have input := (earOld% C13SmallCliqueDenseRows Erdos556External.C13SmallCliqueDenseRows.baseCount)
    T 0 p.symm avoid
  have base : fixed T.a 0=48 := by rw [hA];decide +kernel
  change G.edgeCount≤fixed T.a 0+e+(directed G W K+directed G W P) at input
  have defect : e+2*debt≤169 := by dsimp [debt];omega
  omega

#print axioms excludes
end Erdos556External.C13Order41Dense26
