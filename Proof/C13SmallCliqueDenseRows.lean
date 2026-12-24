module
import all C13SmallCliquePairedRows

/-! Christian Hissibini, private. Couple the near-complete bipartite
exterior to the attachments of the same physical return. -/
namespace Erdos556External.C13SmallCliqueDenseRows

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
set_option maxHeartbeats 0
set_option maxRecDepth 16384

def fixed (a : Fin 3) (q : Fin 12) : Nat :=
  (RamseyC9.edgePairs (clique a)).length+(q.val+11)+C13SmallCliqueTightChords.cap a q+
    C13SmallCliqueShortContactCap.cap a (q.val+11)

private theorem table : ∀ a b : Fin 26,22 ≤ a.val+b.val→a.val+b.val ≤ 25→∀ e : Fin 157,
    C13SixLightCircumference.cap (a.val+b.val) < e.val→e.val ≤ a.val*b.val→
    7 ≤ a.val ∧ 7 ≤ b.val ∧
    6 ≤ a.val-(a.val*b.val-e.val)/2 ∧ 6 ≤ b.val-(a.val*b.val-e.val)/2 := by decide +kernel

private theorem baseCount {n : Nat} {G : Graph n} (T : Triangular G) (q : Fin 12)
    (len : q.val+11=T.route.length) (avoid : ¬G.ContainsCycle 13) :
    G.edgeCount ≤ fixed T.a q+G.edgeCountIn (exterior T).toList+
      (directed G (exterior T) (cliqueSet T.vertices)+directed G (exterior T) (pathSet T)) := by
  let W := exterior T
  let P := pathSet T
  let K := cliqueSet T.vertices
  have apart : Disjoint K P := Finset.disjoint_left.mpr (by
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
    exact T.route.route.exterior i ((C13CliqueNineShortBudget.in_clique T.vertices _).mp hx))
  have cover : K∪P∪W=Finset.univ := Finset.union_compl _
  have outer : Disjoint (K∪P) W := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_compl.mp b) a)
  have all : G.edgeCountIn (Finset.univ : Finset (Fin n)).toList=G.edgeCount := by
    rw [←Graph.edgeCountIn_finRange]
    exact G.edgeCountIn_perm ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr (by simp))
  have split := (liveEdgeSplit%) G (K∪P) W outer
  have inner := (liveEdgeSplit%) G K P apart
  rw [cover,all,inner,symmetric G K P,symmetric G (K∪P) W] at split
  have cuts : directed G W (K∪P)=directed G W K+directed G W P := by
    simp only [symmetric G W,directed_rows,Finset.sum_union apart]
  rw [cuts] at split
  have kSize : K.card=clique T.a := by simp [K,cliqueSet]
  have edges := C13CliqueNineShortBudget.edges_cap G K
  rw [kSize] at edges
  have chords := C13SmallCliqueTightChords.paid T q len
  have kp := C13SmallCliqueShortContactCap.paid T avoid
  change G.edgeCount ≤ fixed T.a q+G.edgeCountIn W.toList+(directed G W K+directed G W P)
  change G.edgeCountIn P.toList ≤ T.route.length+C13SmallCliqueTightChords.cap T.a q at chords
  change directed G P K ≤ C13SmallCliqueShortContactCap.cap T.a T.route.length at kp
  unfold fixed
  rw [len]
  omega

theorem paid {n : Nat} {G : Graph n} (T : Triangular G) (q : Fin 12) (len : q.val+11=T.route.length)
    (brief : T.route.length ≤ 20) (avoid : ¬G.ContainsCycle 13)
    (noSix : ¬∃ z : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (z i) (z j)=true)
    (little : 22 ≤ (exterior T).card) (big : (exterior T).card ≤ 25)
    (dense : C13SixLightCircumference.cap (exterior T).card < G.edgeCountIn (exterior T).toList) :
    let w := (exterior T).card
    let h := (marked T).card
    let e := G.edgeCountIn (exterior T).toList
    ∃ a b : Nat,a+b=w ∧ e ≤ a*b ∧ h ≤ 2+2*((a*b-e)/2) ∧
      G.edgeCount+2*(w-2*((a*b-e)/2)) ≤ fixed T.a q+e+6*w+(clique T.a-3)*h+8 := by
  classical
  let W := exterior T
  let H := marked T
  let P := pathSet T
  let K := cliqueSet T.vertices
  let e := G.edgeCountIn W.toList
  let F := inducedExterior G W
  let tag := exteriorEmbedding W
  change 22≤W.card at little
  change W.card≤25 at big
  change C13SixLightCircumference.cap W.card<e at dense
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
  have fit : e < 157 := by
    have max := C13SmallCliqueExteriorCaps.paid G W (by omega) avoid
    have cap : ∀ w : Fin 26,C13SmallCliqueExteriorCaps.cap w.val ≤ 156 := by decide +kernel
    have broad := cap ⟨W.card,by omega⟩
    change C13SmallCliqueExteriorCaps.cap W.card ≤ 156 at broad
    change e ≤ C13SmallCliqueExteriorCaps.cap W.card at max
    omega
  have rangeA : A.card < 26 := by omega
  have rangeB : B.card < 26 := by omega
  obtain ⟨aMin,bMin,cleanA,cleanB⟩ := table ⟨A.card,rangeA⟩ ⟨B.card,rangeB⟩
    (by change 22 ≤ A.card+B.card;omega) (by change A.card+B.card ≤ 25;omega) ⟨e,fit⟩
    (by change C13SixLightCircumference.cap (A.card+B.card) < e;rw [←sizes];exact dense) capE
  change 7 ≤ A.card at aMin
  change 7 ≤ B.card at bMin
  let debt := (A.card*B.card-e)/2
  change 6 ≤ A.card-debt at cleanA
  change 6 ≤ B.card-debt at cleanB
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
  have oneSide {U V : Finset (Fin n)} (apart : Disjoint U V) (join : U∪V=W)
      (room : 6 ≤ (kept G U V 1).card) (far : 5 ≤ V.card-2) : (H∩kept G U V 1).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x xHit y yHit
    by_contra different
    obtain ⟨xH,xGood⟩ := Finset.mem_inter.mp xHit
    obtain ⟨yH,yGood⟩ := Finset.mem_inter.mp yHit
    obtain ⟨P⟩ := C13SixGoodCut.even (r:=5) G apart 1 (by decide) room far xGood yGood different
    have xMany := (Finset.mem_filter.mp xH).2
    have ySome : 0 < (attachments G T.vertices y).card := by have := (Finset.mem_filter.mp yH).2;omega
    obtain ⟨i,j,ne,first,last⟩ := distinct_labels xMany ySome
    have aFit : 12 ≤ clique T.a+10 := by unfold clique;omega
    exact avoid (forbidden_length G T.vertices T.complete aFit (by decide)
      ⟨x,y,i,j,ne,first,last,P.path,fun i=>
        (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique)
          (by change P.path.vertex i∈W;rw [←join];exact P.contained i)⟩)
  have fewA := oneSide apart cover (by change 6 ≤ U.card;omega) (by omega)
  have fewB := oneSide apart.symm (by rw [Finset.union_comm,cover]) (by change 6 ≤ V.card;omega) (by omega)
  have hUS : (H∩S).card ≤ 2 := by
    have distribute : H∩S=(H∩U)∪(H∩V) := Finset.inter_union_distrib_left _ _ _
    rw [distribute]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add fewA fewB)
  have hr : Disjoint S R := Finset.disjoint_left.mpr (fun _ s r=>(Finset.mem_sdiff.mp r).2 s)
  have sr : S∪R=W := Finset.union_sdiff_of_subset sSub
  have hs : H⊆W := Finset.filter_subset _ _
  have hCover : (H∩S)∪(H∩R)=H := by
    rw [←Finset.inter_union_distrib_left,sr,Finset.inter_eq_left.mpr hs]
  have hSizes := Finset.card_union_of_disjoint
    (hr.mono (Finset.inter_subset_right : H∩S⊆S) (Finset.inter_subset_right : H∩R⊆R))
  rw [hCover] at hSizes
  have hR : (H∩R).card ≤ R.card := Finset.card_le_card Finset.inter_subset_right
  have blocks : H.card ≤ 2+2*debt := by omega
  have pathU := C13SmallCliquePairedRows.paid brief apart (cover ▸ Finset.Subset.refl W) 1
    (by change 5 ≤ U.card;omega) (by omega)
  have pathV := C13SmallCliquePairedRows.paid brief apart.symm
    (by rw [Finset.union_comm,cover]) 1 (by change 5 ≤ V.card;omega) (by omega)
  change (∑ z∈U,(row G (pathSet T) z).card)≤3*U.card+3 at pathU
  change (∑ z∈V,(row G (pathSet T) z).card)≤3*V.card+3 at pathV
  have routeS : directed G S P ≤ 3*S.card+6 := by
    rw [directed_rows,Finset.sum_union uv,sCount]
    change (∑ z∈U,(row G (pathSet T) z).card)+(∑ z∈V,(row G (pathSet T) z).card) ≤ _
    omega
  let mark (z : Fin n) : Nat := if z∈H then 1 else 0
  have markedSum (D : Finset (Fin n)) : (∑ z∈D,mark z)=(H∩D).card := by
    unfold mark
    rw [←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
    congr 1
    ext z
    simp only [Finset.mem_filter,Finset.mem_inter,and_comm]
  have anchorEq (z : Fin n) : (row G K z).card=(attachments G T.vertices z).card :=
    (earOld% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.anchorCount) T z
  have markedBound (z : Fin n) (hz : z∈W) :
      (attachments G T.vertices z).card ≤ clique T.a-1 :=
    (earOld% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
      G T.vertices T.complete T.maximal
      ((earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) hz)
  have lightBound (z : Fin n) (hz : z∈W) (off : z∉H) :
      (attachments G T.vertices z).card ≤ 1 := by
    by_contra! bad
    exact off (Finset.mem_filter.mpr ⟨hz,by omega⟩)
  have aPos : 3 ≤ clique T.a := by unfold clique;omega
  have anchorsS : directed G S K ≤ S.card+(clique T.a-2)*(H∩S).card := by
    rw [directed_rows]
    have perRow (z : Fin n) (hz : z∈S) : (row G K z).card ≤ 1+(clique T.a-2)*mark z := by
      rw [anchorEq]
      by_cases inc : z∈H
      · have bound := markedBound z (sSub hz)
        simp only [mark,inc,ite_true,Nat.mul_one]
        omega
      simpa only [mark,inc,ite_false,Nat.mul_zero,Nat.add_zero] using lightBound z (sSub hz) inc
    have sum := Finset.sum_le_sum (s:=S) perRow
    rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,
      ←Finset.mul_sum,markedSum] at sum
    exact sum
  have outerR : directed G R K+directed G R P ≤ 6*R.card+(clique T.a-3)*(H∩R).card := by
    rw [directed_rows,directed_rows,←Finset.sum_add_distrib]
    have perRow (z : Fin n) (hz : z∈R) : (row G K z).card+(row G P z).card ≤ 6+(clique T.a-3)*mark z := by
      have hzW := (Finset.mem_sdiff.mp hz).1
      rw [anchorEq]
      change (attachments G T.vertices z).card+(row G (pathSet T) z).card ≤ _
      rw [(earOld% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.slotCount)]
      by_cases inc : z∈H
      · have cut := markedBound z hzW
        have path := C13SmallCliqueRowBounds.marked_row T (by omega) inc
        simp only [mark,inc,ite_true,Nat.mul_one]
        omega
      have cut := lightBound z hzW inc
      simp only [mark,inc,ite_false,Nat.mul_zero,Nat.add_zero]
      by_cases active : 0 < (attachments G T.vertices z).card
      · have path := C13SmallCliqueRowBounds.attached_row T (by omega) hzW active
        omega
      have path := C13SmallCliqueRowBounds.any T (by omega) hzW
      omega
    have sum := Finset.sum_le_sum (s:=R) perRow
    have rhs : (∑ z∈R,(6+(clique T.a-3)*mark z))=6*R.card+(clique T.a-3)*(H∩R).card := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm R.card,
        ←Finset.mul_sum,markedSum]
    rwa [rhs] at sum
  have pay : directed G W K+directed G W P+2*S.card ≤ 6*W.card+(clique T.a-3)*H.card+8 := by
    have split (D : Finset (Fin n)) : directed G W D=directed G S D+directed G R D := by
      rw [directed_rows,←sr,Finset.sum_union hr,←directed_rows,←directed_rows]
    rw [split K,split P]
    have gain : (clique T.a-2)*(H∩S).card=(clique T.a-3)*(H∩S).card+(H∩S).card := by
      rw [show clique T.a-2=clique T.a-3+1 by omega,Nat.add_mul,Nat.one_mul]
    have aggregate : (clique T.a-3)*H.card =
        (clique T.a-3)*(H∩S).card+(clique T.a-3)*(H∩R).card := by rw [hSizes,Nat.mul_add]
    rw [gain] at anchorsS
    rw [aggregate]
    clear * - hUS routeS anchorsS outerR rCount sSub
    have q := Finset.card_le_card sSub
    omega
  have input := baseCount T q len avoid
  refine ⟨A.card,B.card,sizes.symm,capE,blocks,?_⟩
  change G.edgeCount+2*(W.card-2*debt) ≤ fixed T.a q+e+6*W.card+(clique T.a-3)*H.card+8
  have estimate : G.edgeCount ≤ fixed T.a q+e+(directed G W K+directed G W P) := input
  clear * - sMin pay estimate
  omega

#print axioms paid
end Erdos556External.C13SmallCliqueDenseRows
