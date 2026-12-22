module
import all C13Order43ExteriorLedger

/-! Christian Hissibini, private. In the dense 28-vertex exterior,
the true bipartite cut supplies both shores with clean endpoints. -/
namespace Erdos556External.C13Order44DenseCut

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked)
open C13SmallCliqueMarkedBlocks (clique)
open C13SmallCliqueChordCap (pathSet)
open C13SixNearCutBudget (inducedExterior exteriorEmbedding)
open C13SixGoodCut (kept totalDefect)
open C13CliqueNineShortBudget (cliqueSet)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed symmetric)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

structure DenseParts {n : Nat} (G : Graph n) (W : Finset (Fin n)) where
  A : Finset (Fin n)
  B : Finset (Fin n)
  apart : Disjoint A B
  cover : A∪B=W
  product : G.edgeCountIn W.toList≤A.card*B.card
  balanceA : 11≤A.card
  balanceB : 11≤B.card
  cleanA : 6≤(kept G A B 1).card
  cleanB : 6≤(kept G B A 1).card
  defectA : totalDefect G A B=A.card*B.card-G.edgeCountIn W.toList
  defectB : totalDefect G B A=A.card*B.card-G.edgeCountIn W.toList

private def low (w : Nat) : Nat := if w=27 then 171 else 184

private theorem table : ∀ w a : Fin 29,w.val=27 ∨ w.val=28 → a.val≤w.val →
    low w.val≤a.val*(w.val-a.val) →
    11≤a.val ∧ 11≤w.val-a.val ∧
    6≤a.val-(a.val*(w.val-a.val)-low w.val)/2 ∧
    6≤w.val-a.val-(a.val*(w.val-a.val)-low w.val)/2 := by decide +kernel

theorem recruitEither {n : Nat} (G : Graph n) (W : Finset (Fin n)) {w : Nat}
    (width : W.card=w) (choice : w=27 ∨ w=28)
    (avoid : ¬G.ContainsCycle 13)
    (noSix : ¬∃ z : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (z i) (z j)=true)
    (dense : low w≤G.edgeCountIn W.toList) : Nonempty (DenseParts G W) := by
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
    have boundary : C13SixLightCircumference.cap w+1=low w := by
      rcases choice with rfl|rfl <;> decide
    change low w≤e at dense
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
  let wide : Fin 29 := ⟨w,by omega⟩
  let idx : Fin 29 := ⟨A.card,by omega⟩
  have best : low wide.val ≤ idx.val*(wide.val-idx.val) := by
    change low w≤A.card*(w-A.card)
    rw [show w-A.card=B.card by omega]
    exact dense.trans product
  obtain ⟨aMin,bMin,aSlot,bSlot⟩ := table wide idx choice (by change A.card≤w;omega) best
  change 11≤A.card at aMin
  change 11≤w-A.card at bMin
  change 6≤A.card-(A.card*(w-A.card)-low w)/2 at aSlot
  change 6≤w-A.card-(A.card*(w-A.card)-low w)/2 at bSlot
  rw [show w-A.card=B.card by omega] at bMin aSlot bSlot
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

theorem recruit {n : Nat} (G : Graph n) (W : Finset (Fin n)) (width : W.card=28)
    (avoid : ¬G.ContainsCycle 13)
    (noSix : ¬∃ z : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (z i) (z j)=true)
    (dense : 184≤G.edgeCountIn W.toList) : Nonempty (DenseParts G W) :=
  recruitEither G W width (.inr rfl) avoid noSix dense

theorem recruit27 {n : Nat} (G : Graph n) (W : Finset (Fin n)) (width : W.card=27)
    (avoid : ¬G.ContainsCycle 13)
    (noSix : ¬∃ z : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (z i) (z j)=true)
    (dense : 171≤G.edgeCountIn W.toList) : Nonempty (DenseParts G W) :=
  recruitEither G W width (.inl rfl) avoid noSix dense

theorem atMostOneMarked {n : Nat} {G : Graph n} (T : Triangular G)
    (avoid : ¬G.ContainsCycle 13)
    {A B : Finset (Fin n)} (apart : Disjoint A B) (cover : A∪B=exterior T)
    (room : 6≤(kept G A B 1).card) (far : 11≤B.card) :
    (marked T∩kept G A B 1).card≤1 := by
  apply Finset.card_le_one.mpr
  intro x xHit y yHit
  by_contra different
  obtain ⟨xH,xGood⟩ := Finset.mem_inter.mp xHit
  obtain ⟨yH,yGood⟩ := Finset.mem_inter.mp yHit
  obtain ⟨P⟩ := C13SixGoodCut.even (r:=5) G apart 1 (by decide) room (by omega) xGood yGood different
  have xMany := (Finset.mem_filter.mp xH).2
  have ySome : 0 < (attachments G T.vertices y).card := by have := (Finset.mem_filter.mp yH).2;omega
  obtain ⟨i,j,ne,first,last⟩ := distinct_labels xMany ySome
  have aFit : 12 ≤ clique T.a+10 := by unfold clique;omega
  exact avoid (forbidden_length G T.vertices T.complete aFit (by decide)
    ⟨x,y,i,j,ne,first,last,P.path,fun i=>
      (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique)
        (by change P.path.vertex i∈exterior T;rw [←cover];exact P.contained i)⟩)

#print axioms recruit
#print axioms atMostOneMarked
end Erdos556External.C13Order44DenseCut
