module
public meta import Lean.PrivateName
import all C13Order44CrownPaid
import all C13ExteriorFivePathBound
import all C13Order44CleanFee

/-! Christian Hissibini, private. The highest-contact rows cannot carry
long exterior paths in the two five-clique profiles of order 44. -/
namespace Erdos556External.C13Order44CrownLedger

open RamseyC12 C12CliqueExteriorPaths C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13SmallCliqueChordCap (pathSet)
open C13CliqueNineShortBudget (cliqueSet)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed symmetric)
open C13Order44CrownEmbedding (ModeOf)
open C13Order44CrownPaid (support contactCount no_exterior_path)
open C13SmallCliqueDenseRows (fixed)
open C13SmallCliqueExteriorCaps (cap)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

private def score (w f b top h : Nat) : Nat :=
  let l := w-h
  f+min b (cap l+min (3*h) (cap h)+h*l)+(top-1)*w+h

private theorem first : ∀ h : Fin 28,score 27 48 170 6 h.val<377 := by decide +kernel
private theorem third : ∀ h : Fin 26,score 25 60 145 7 h.val<377 := by decide +kernel

macro "reuseCrown%" mod:ident name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore mod.getId name.getId))

private theorem coreLedger {n : Nat} {G : Graph n} (T : Triangular G) {m : Fin 4}
    (h : ModeOf T m) (q : Fin 12) (len : q.val+11=T.route.length)
    (avoid : ¬G.ContainsCycle 13) :
    G.edgeCount≤fixed T.a q+G.edgeCountIn (exterior T).toList+
      (∑ z∈exterior T,(support h z).length) := by
  let W := exterior T
  let K := cliqueSet T.vertices
  let P := pathSet T
  have dis : Disjoint K P := Finset.disjoint_left.mpr (by
    intro z hz hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hp
    exact T.route.route.exterior i ((C13CliqueNineShortBudget.in_clique T.vertices _).mp hz))
  have add : directed G W K+directed G W P=directed G W (K∪P) := by
    rw [symmetric G W K,symmetric G W P,symmetric G W (K∪P),directed_rows,
      directed_rows,directed_rows,Finset.sum_union dis]
  have ledger := (earOld% C13SmallCliqueDenseRows Erdos556External.C13SmallCliqueDenseRows.baseCount)
    T q len avoid
  change G.edgeCount≤fixed T.a q+G.edgeCountIn W.toList+(directed G W K+directed G W P) at ledger
  rw [add,directed_rows] at ledger
  simp only [contactCount h]
  exact ledger

private theorem closes {n : Nat} {G : Graph n} (T : Triangular G) {m : Fin 4}
    (h : ModeOf T m) (q : Fin 12) (len : q.val+11=T.route.length)
    (avoid : ¬G.ContainsCycle 13) (dense : 377≤G.edgeCount)
    {w fee b top : Nat} (width : (exterior T).card=w) (wSmall : w≤34)
    (price : fixed T.a q=fee) (sparse : G.edgeCountIn (exterior T).toList≤b)
    (rowTop : C13Order44CrownModel.cap m=top)
    (covered : ∀ i≤w,score w fee b top i<377)
    (forbid : ∀ {H : Finset (Fin n)},H⊆exterior T →
      (∀ z∈H,top≤(support h z).length) → G.edgeCountIn H.toList≤3*H.card) :
    False := by
  classical
  let W := exterior T
  let F (z : Fin n) := (support h z).length
  let H := W.filter (fun z=>top≤F z)
  let L := W\H
  have hSub : H⊆W := Finset.filter_subset _ _
  have lSub : L⊆W := Finset.sdiff_subset
  have apart : Disjoint H L := Finset.disjoint_left.mpr (fun _ hH hL=>(Finset.mem_sdiff.mp hL).2 hH)
  have whole : H∪L=W := Finset.union_sdiff_of_subset hSub
  have sizes := Finset.card_union_of_disjoint apart
  rw [whole,width] at sizes
  have split := (liveEdgeSplit%) G H L apart
  rw [whole] at split
  have cross : directed G H L≤H.card*L.card := by
    rw [directed_rows]
    have each (z : Fin n) (_ : z∈H) : (row G L z).card≤L.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have sum := Finset.sum_le_sum each
    rwa [Finset.sum_const,Nat.nsmul_eq_mul] at sum
  have hCap := le_min (forbid hSub fun _ hz=>(Finset.mem_filter.mp hz).2)
    (C13SmallCliqueExteriorCaps.paid G H (by omega) avoid)
  have lCap := C13SmallCliqueExteriorCaps.paid G L (by omega) avoid
  have exteriorCap : G.edgeCountIn W.toList≤min b (cap L.card+min (3*H.card) (cap H.card)+H.card*L.card) :=
    le_min sparse (by omega)
  have pay (z : Fin n) (hz : z∈W) : F z≤top-1+(if z∈H then 1 else 0) := by
    by_cases atH : z∈H
    · have maximum := C13Order44CrownPaid.row_le h hz avoid
      rw [rowTop] at maximum
      have fee : top≤F z := (Finset.mem_filter.mp atH).2
      change F z≤top at maximum
      simp [atH]
      omega
    simp [atH]
    by_contra! many
    exact atH (Finset.mem_filter.mpr ⟨hz,by omega⟩)
  have sum := Finset.sum_le_sum pay
  rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,Nat.mul_one,width,
    show W.filter (·∈H)=H from by
      ext z
      exact ⟨fun hz=>(Finset.mem_filter.mp hz).2,fun hz=>Finset.mem_filter.mpr ⟨hSub hz,hz⟩⟩] at sum
  have ledger := coreLedger T h q len avoid
  rw [price] at ledger
  have number := covered H.card (by omega)
  unfold score at number
  dsimp only at number
  rw [show w-H.card=L.card by omega] at number
  change G.edgeCount≤fee+G.edgeCountIn W.toList+(∑ z∈W,F z) at ledger
  rw [Nat.mul_comm w (top-1)] at sum
  clear * - dense exteriorCap ledger sum number
  omega

theorem eleven {n : Nat} {G : Graph n} (T : Triangular G) (clique : T.a=2)
    (len : T.route.length=11) (width : (exterior T).card=27)
    (avoid : ¬G.ContainsCycle 13) (dense : 377≤G.edgeCount)
    (sparse : G.edgeCountIn (exterior T).toList≤170) : False := by
  let h : ModeOf T 0 := ⟨len.symm,by rw [clique];decide⟩
  refine closes T h 0 len.symm avoid dense width (by decide)
    (show fixed T.a 0=48 by rw [clique];decide) sparse (by decide : C13Order44CrownModel.cap 0=6)
    (fun i fit=>first ⟨i,by omega⟩) ?_
  intro H sub high
  by_contra! many
  obtain ⟨u,v,⟨P⟩⟩ := C13ExteriorFivePathBound.exists_path G H many
  let path : On (relation G) 5 u v (↑(exterior T) : Set (Fin n)) :=
    ⟨P.path,fun i=>sub (P.contained i)⟩
  exact no_exterior_path h .eleven (head_mem path) (tail_mem path) avoid
    (high u (head_mem P)) (high v (tail_mem P)) path (by decide)

theorem thirteen {n : Nat} {G : Graph n} (T : Triangular G) (clique : T.a=2)
    (len : T.route.length=13) (width : (exterior T).card=25)
    (avoid : ¬G.ContainsCycle 13) (dense : 377≤G.edgeCount)
    (sparse : G.edgeCountIn (exterior T).toList≤145) : False := by
  let h : ModeOf T 1 := ⟨len.symm,by rw [clique];decide⟩
  refine closes T h 2 len.symm avoid dense width (by decide)
    (show fixed T.a 2=60 by rw [clique];decide) sparse (by decide : C13Order44CrownModel.cap 1=7)
    (fun i fit=>third ⟨i,by omega⟩) ?_
  intro H sub high
  by_contra! many
  obtain ⟨u,v,⟨P⟩⟩ :=
    (reuseCrown% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.path_four) G H many
  let path : On (relation G) 4 u v (↑(exterior T) : Set (Fin n)) :=
    ⟨P.path,fun i=>sub (P.contained i)⟩
  exact no_exterior_path h .thirteen (head_mem path) (tail_mem path) avoid
    (high u (head_mem P)) (high v (tail_mem P)) path (by decide)

theorem denseEleven {n : Nat} {G : Graph n} (T : Triangular G) (clique : T.a=2)
    (len : T.route.length=11) (width : (exterior T).card=27)
    (avoid : ¬G.ContainsCycle 13)
    (noSix : ¬∃ z : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (z i) (z j)=true)
    (dense : 377≤G.edgeCount) (exteriorDense : 171≤G.edgeCountIn (exterior T).toList) : False := by
  classical
  let W := exterior T
  let h : ModeOf T 0 := ⟨len.symm,by rw [clique];decide⟩
  obtain ⟨D⟩ := C13Order44DenseCut.recruit27 G W width avoid noSix exteriorDense
  have rowBound (z : Fin n) (hz : z∈W) :
      (row G (cliqueSet T.vertices∪pathSet T) z).card≤6 := by
    rw [←contactCount h]
    exact C13Order44CrownPaid.row_le h hz avoid
  have fees := C13Order44CleanFee.paysRows T D avoid (by omega) 6 (by decide) rowBound
  simp only [←contactCount h] at fees
  change (∑ z∈W,(support h z).length)≤4*W.card+2*(C13SmallCliqueMarkedBlocks.clique T.a-2)+6+
    (6-4)*(W\C13Order44CleanFee.clean D).card at fees
  rw [width,show C13SmallCliqueMarkedBlocks.clique T.a=5 by rw [clique];decide] at fees
  have dirty := C13Order44CleanFee.dirtyCap D
  have sides := Finset.card_union_of_disjoint D.apart
  rw [D.cover,width] at sides
  have ceiling : D.A.card*D.B.card≤182 := by
    have checked : ∀ a : Fin 28,a.val*(27-a.val)≤182 := by decide +kernel
    have bound := checked ⟨D.A.card,by omega⟩
    change D.A.card*(27-D.A.card)≤182 at bound
    rwa [show 27-D.A.card=D.B.card by omega] at bound
  have total := coreLedger T h 0 len.symm avoid
  rw [show fixed T.a 0=48 by rw [clique];decide] at total
  have capE := D.product
  change 171≤G.edgeCountIn W.toList at exteriorDense
  change G.edgeCount≤48+G.edgeCountIn W.toList+(∑ z∈W,(support h z).length) at total
  omega

theorem triangle13 {n : Nat} {G : Graph n} (T : Triangular G) (clique : T.a=0)
    (len : T.route.length=13) (width : (exterior T).card=27)
    (avoid : ¬G.ContainsCycle 13) (dense : 377≤G.edgeCount)
    (sparse : G.edgeCountIn (exterior T).toList≤170) : False := by
  let h : ModeOf T 2 := ⟨len.symm,by rw [clique];decide⟩
  refine closes T h 2 len.symm avoid dense width (by decide)
    (show fixed T.a 2=48 by rw [clique];decide) sparse (by decide : C13Order44CrownModel.cap 2=6)
    (fun i fit=>first ⟨i,by omega⟩) ?_
  intro H sub high
  have empty (x : Fin n) (hx : x∈H) : (row G H x).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨yH,lead⟩ := Finset.mem_filter.mp hy
    let path := (reuseCrown% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.edgePath)
      (sub hx) (sub yH) lead
    exact no_exterior_path h .triangle (sub hx) (sub yH) avoid
      (high x hx) (high y yH) path (by decide)
  have charged : directed G H H=0 := by
    rw [directed_rows]
    exact Finset.sum_eq_zero empty
  rw [C13PartitionEdgeLedger.diagonal] at charged
  omega

theorem four12 {n : Nat} {G : Graph n} (T : Triangular G) (clique : T.a=1)
    (len : T.route.length=12) (width : (exterior T).card=27)
    (avoid : ¬G.ContainsCycle 13) (dense : 377≤G.edgeCount)
    (sparse : G.edgeCountIn (exterior T).toList≤170) : False := by
  let h : ModeOf T 3 := ⟨len.symm,by rw [clique];decide⟩
  have total := coreLedger T h 1 len.symm avoid
  rw [show fixed T.a 1=53 by rw [clique];decide] at total
  have fees (z : Fin n) (hz : z∈exterior T) : (support h z).length≤5 :=
    C13Order44CrownPaid.row_le h hz avoid
  have sum := Finset.sum_le_sum fees
  rw [Finset.sum_const,Nat.nsmul_eq_mul,width] at sum
  omega

#print axioms denseEleven
#print axioms triangle13
#print axioms four12
#print axioms eleven
#print axioms thirteen
end Erdos556External.C13Order44CrownLedger
