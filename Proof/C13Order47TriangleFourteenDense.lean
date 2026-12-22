module
import all C13NearCompleteCutFees
import all C13Order45TuranReturn
import all C13Order45Dense30
import all C13Order45FourteenSlots

/-! The full exterior and its large induced subgraphs cannot attain
the bipartite threshold in a fourteen-edge return to a maximal triangle. -/
namespace Erdos556External.C13Order47TriangleFourteenDense

open RamseyC12 C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13SmallCliqueMarkedBlocks (clique)
open C13SmallCliqueChordCap (pathSet)
open C13CliqueNineShortBudget (cliqueSet)
open C13SixGoodCut (kept totalDefect)
open C13SixNearCutBudget (inducedExterior exteriorEmbedding)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed symmetric)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def threshold (m : Nat) : Nat := (m-1)*(m-1)/4+2

private theorem resources : ∀ m a : Fin 30, 27 ≤ m.val → a.val ≤ m.val →
    threshold m.val ≤ a.val*(m.val-a.val) →
    11≤a.val ∧ 11≤m.val-a.val ∧
    6≤a.val-(a.val*(m.val-a.val)-threshold m.val)/4 ∧
    6≤m.val-a.val-(a.val*(m.val-a.val)-threshold m.val)/4 ∧
    a.val*(m.val-a.val)≤210 ∧
    2*(29-m.val)+4*((a.val*(m.val-a.val)-threshold m.val)/4)≤14 := by
  decide +kernel

private theorem excludes_on {n : Nat} {G : Graph n} (T : Triangular G) (tri : T.a=0)
    (length : T.route.length=14) (width : (exterior T).card=29)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount)
    (W : Finset (Fin n)) (inside : W⊆exterior T) (small : 27≤W.card)
    (large : threshold W.card ≤ G.edgeCountIn W.toList)
    (outside : W=exterior T ∨ G.edgeCountIn (exterior T).toList≤197) : False := by
  classical
  let e := G.edgeCountIn W.toList
  let F := inducedExterior G W
  let tag := exteriorEmbedding W
  let K := cliqueSet T.vertices
  let P := pathSet T
  let fee (z : Fin n) := (row G (K∪P) z).card
  have limit : W.card≤29 := (Finset.card_le_card inside).trans_eq width
  have exactEdges : F.edgeCount=e := (oldExteriorEdges%) G W
  have bip : (relation F).Bipartite := by
    by_contra odd
    have smallClique : C13SixLightCircumference.NoSeven (relation F) := by
      rintro ⟨f,edges⟩
      have no := T.maximal
      rw [show clique T.a=3 by rw [tri];decide] at no
      let clip : Fin 4 ↪ Fin 7 := ⟨Fin.castLE (by decide),Fin.castLE_injective _⟩
      exact no ⟨(clip.trans f).trans tag,fun i j ne=>edges (clip i) (clip j) (fun eq=>ne (clip.injective eq))⟩
    have free : ¬F.ContainsCycle 13 := by
      rintro ⟨f,once,edges⟩
      exact avoid ⟨tag∘f,tag.injective.comp once,edges⟩
    have cap := C13SixLightCircumference.nonBipartite F (by omega) (by omega) smallClique odd free
    rw [exactEdges] at cap
    have numerical : ∀ m : Fin 30,27≤m.val →
        C13SixLightCircumference.cap m.val < threshold m.val := by decide +kernel
    exact (not_lt_of_ge (large.trans cap)) (numerical ⟨W.card,by omega⟩ small)
  obtain ⟨A,B,apart,coverW,qa,qb⟩ := (oldExteriorSplit%) G W bip
  have counted := (denseThirtyCross%) G apart coverW qa qb
  have sizes := Finset.card_union_of_disjoint apart
  rw [coverW] at sizes
  have product : e≤A.card*B.card := by
    change G.edgeCountIn W.toList≤_
    rw [counted,directed_rows]
    have cap := Finset.sum_le_sum (s:=A) (fun z _=>
      Finset.card_le_card (Finset.filter_subset (fun y=>G.adj z y=true) B))
    simpa [row] using cap
  let idx : Fin 30 := ⟨A.card,by omega⟩
  let sz : Fin 30 := ⟨W.card,by omega⟩
  have bSize : W.card - A.card = B.card := by omega
  have best : threshold sz.val ≤ idx.val*(sz.val-idx.val) := by
    change threshold W.card≤A.card*(W.card-A.card)
    rw [bSize]
    exact large.trans product
  obtain ⟨aFar,bFar,aRoom,bRoom,cap,bulk⟩ := resources sz idx small (by change A.card≤W.card;omega) best
  change 11≤A.card at aFar
  change 11≤W.card-A.card at bFar
  change 6≤A.card-(A.card*(W.card-A.card)-threshold W.card)/4 at aRoom
  change 6≤W.card-A.card-(A.card*(W.card-A.card)-threshold W.card)/4 at bRoom
  change A.card*(W.card-A.card)≤210 at cap
  change 2*(29-W.card)+4*((A.card*(W.card-A.card)-threshold W.card)/4)≤14 at bulk
  rw [bSize] at bFar aRoom bRoom cap bulk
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
  change threshold W.card≤e at large
  have difference := Nat.div_le_div_right (Nat.sub_le_sub_left large (A.card*B.card)) (c:=4)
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
  have cSize : C.card=U.card+V.card := Finset.card_union_of_disjoint cApart
  have under : (exterior T\C).card ≤ 29-W.card+2*((A.card*B.card-e)/4) := by
    have count := Finset.card_sdiff_of_subset (sub.trans inside)
    rw [width] at count
    have wStock := Finset.card_le_card sub
    omega
  have separate : Disjoint K P := Finset.disjoint_left.mpr (by
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
    exact T.route.route.exterior i ((C13CliqueNineShortBudget.in_clique T.vertices _).mp hx))
  have divide (X : Finset (Fin n)) : directed G X (K∪P)=directed G X K+directed G X P := by
    simp only [symmetric G X,directed_rows,Finset.sum_union separate]
  have rows (z : Fin n) (hz : z∈exterior T) : fee z≤6 := by
    have eq : (row G (K∪P) z).card=(row G K z).card+(row G P z).card := by
      have both : row G (K∪P) z=row G K z∪row G P z := by
        ext i
        simp only [row,Finset.mem_filter,Finset.mem_union]
        tauto
      have dis : Disjoint (row G K z) (row G P z) :=
        separate.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [both,Finset.card_union_of_disjoint dis]
    unfold fee
    rw [eq]
    have up := (priorTuran% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
      G T.vertices T.complete T.maximal
      ((priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) hz)
    have seat := C13Order45FourteenSlots.cap T (.inl tri) length hz avoid
    unfold K P
    rw [(priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.slotCount),
        (priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.anchorCount)]
    have ck : clique T.a=3 := by rw [tri];decide
    omega
  have pay := C13NearCompleteCutFees.paysRows T apart (coverW.symm ▸ inside) 3 roomU roomV
    (by omega) (by omega) avoid (by omega) 6 (by decide) rows
  change (∑ z∈exterior T,fee z)≤4*(exterior T).card+2*(clique T.a-2)+6+(6-4)*(exterior T\C).card at pay
  rw [width,show clique T.a=3 by rw [tri];decide] at pay
  have base := (priorTuran% C13SmallCliqueDenseRows Erdos556External.C13SmallCliqueDenseRows.baseCount)
    T 3 length.symm avoid
  rw [show C13SmallCliqueDenseRows.fixed T.a 3=50 by rw [tri];decide,←divide,directed_rows] at base
  change G.edgeCount≤50+G.edgeCountIn (exterior T).toList+(∑ z∈exterior T,fee z) at base
  have estimate : (∑ z∈exterior T,fee z)≤124+2*(29-W.card)+4*((A.card*B.card-e)/4) := by
    clear * - pay under
    omega
  rcases outside with eq|smallCut
  · have size : W.card=29 := (congrArg Finset.card eq).trans width
    rw [←eq] at base
    have bound : e+4*((A.card*B.card-e)/4)≤210 := by omega
    change G.edgeCount≤50+e+(∑ z∈W,fee z) at base
    have same : (∑ z∈W,fee z)=(∑ z∈exterior T,fee z) := by rw [eq]
    clear * - estimate base bound size same dense
    omega
  have remainderFee : (∑ z∈exterior T,fee z)≤138 := by
    clear * - bulk estimate difference
    omega
  omega

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (tri : T.a=0)
    (length : T.route.length=14) (width : (exterior T).card=29)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount)
    (large : 198≤G.edgeCountIn (exterior T).toList) : False := by
  apply excludes_on T tri length width avoid dense (exterior T) (Finset.Subset.rfl) (by omega) ?_ (.inl rfl)
  rwa [width, show threshold 29=198 by decide]

theorem hereditary {n : Nat} {G : Graph n} (T : Triangular G) (tri : T.a=0)
    (length : T.route.length=14) (width : (exterior T).card=29)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount)
    (W : Finset (Fin n)) (inside : W⊆exterior T) (small : 27≤W.card) :
    G.edgeCountIn W.toList < threshold W.card := by
  by_contra! large
  have wCap : G.edgeCountIn (exterior T).toList≤197 := by
    by_contra! many
    exact excludes T tri length width avoid dense many
  exact excludes_on T tri length width avoid dense W inside small large (.inr wCap)

#print axioms excludes
#print axioms hereditary
end Erdos556External.C13Order47TriangleFourteenDense
