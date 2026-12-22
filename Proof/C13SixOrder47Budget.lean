module
public meta import Lean.PrivateName
import all C13SixActiveDebit
import all C13SixRichDebit
import all C13SixBipartiteBudget

/-! Christian Hissibini, private. Bound the same physical exterior
using the marked-edge and active-cut debits, then pay the five
remaining order-47 profiles from the actual bipartition. -/
namespace Erdos556External.C13SixOrder47Budget

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueNineShortBudget C13CliqueSixLongRows C13CliqueSixLongBudget
open C13CliqueSixOffRows
open C13CliqueTenRowLedger (row directed_rows)
open C13CliqueSixPathContacts (ends)
open C12ShortCircumference (relation)
open C13PartitionEdgeLedger (directed symmetric)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "order47Split%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueNineLongBudget
    `Erdos556External.C13CliqueNineLongBudget.edge_split))
macro "order47RowBill%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueSixLongBudget
    `Erdos556External.C13CliqueSixLongBudget.bill_attach))

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

private def firstCost (p h j : Nat) : Nat :=
  22+p+(if j=2 then 2 else if j=1 then 7 else 8)+4*(h+j)

private def rowLimit (u j : Nat) : Nat :=
  4*u+C13CliqueSixOffContacts.bonus u j

private def debit (active : Nat) (rich : Bool) : Nat :=
  max (3*active) (if rich then 18 else 0)

private def crossLimit (u active : Nat) : Nat :=
  if active=0 then C13CliqueSixActiveCut.emptyCap u else 2*u+active-6

private def edgeLimit (u h active : Nat) (rich : Bool) : Nat :=
  min (cap u) ((if rich then 5*h/2 else 2*h)+cap (u-h)+min (h*(u-h)) (crossLimit u active))

private theorem table : ∀ p : Fin 14,11≤p.val →
  let u := 40-p.val
  ∀ h : Fin 30,h.val≤u → ∀ j : Fin 3,∀ active : Fin 30,∀ rich : Bool,
    (active.val=0 ∨ (3≤active.val ∧ active.val≤u-h.val ∧ 3≤h.val)) →
    (rich=true → 6≤h.val) →
    C13OddRimBudget.manuscriptFloor 47+debit active.val rich ≤
      firstCost p.val h.val j.val+rowLimit u j.val+edgeLimit u h.val active.val rich →
    u=29 ∧ firstCost p.val h.val j.val+rowLimit u j.val+200≤C13OddRimBudget.manuscriptFloor 47 ∧
      firstCost p.val h.val j.val+(4*u+9-12)+edgeLimit u h.val active.val rich<
        C13OddRimBudget.manuscriptFloor 47 := by decide +kernel

private theorem closes (M : Shortest G f 6) (long : 11≤M.length) (brief : M.length≤13)
    (W : Finset (Fin n)) (outside : ∀ x∈W,x∉Set.range f)
    (off : ∀ x∈W,x∉Set.range M.route.path.vertex) (avoid : ¬G.ContainsCycle 13)
    (width : W.card=40-M.length)
    (dense : C13OddRimBudget.manuscriptFloor 47 ≤
      firstCost M.length (marked G f W).card (ends M)+
        (∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0)))+G.edgeCountIn W.toList) :
    False := by
  classical
  let H := marked G f W
  let L := W\H
  let j := ends M
  let fee := ∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0))
  have sub : H⊆W := Finset.filter_subset _ _
  have fit := Finset.card_le_card sub
  have lWidth : L.card=W.card-H.card := Finset.card_sdiff_of_subset sub
  have apart : Disjoint H L := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have cover : H∪L=W := Finset.union_sdiff_of_subset sub
  have decomp := (order47Split%) G H L apart
  rw [cover] at decomp
  have crossSimple : directed G H L≤H.card*L.card := by
    rw [directed_rows]
    exact (Finset.sum_le_sum (s:=H) (fun x (_ : x∈H)=>Finset.card_le_card
      (Finset.filter_subset (fun y=>G.adj x y=true) L))).trans_eq (by simp)
  have lBound : G.edgeCountIn L.toList≤cap (W.card-H.card) := by
    rw [←lWidth]
    exact C13CliqueSixRemainder.paid G L (by omega) avoid
  have wBound : G.edgeCountIn W.toList≤cap W.card :=
    C13CliqueSixRemainder.paid G W (by omega) avoid
  obtain ⟨paidH,hasRich⟩ := C13SixRichDebit.paid M long W outside off
  have plain : fee≤rowLimit W.card j := C13CliqueSixOffContacts.paid M long W outside off
  have hCase : ∃ rich : Bool,(rich=true→6≤H.card) ∧
      G.edgeCountIn H.toList≤(if rich then 5*H.card/2 else 2*H.card) ∧
      fee+(if rich then 18 else 0)≤rowLimit W.card j := by
    rcases hasRich with e|⟨six,paid⟩
    · exact ⟨false,by simp,by simpa using e,by simpa using plain⟩
    change fee+18≤rowLimit W.card j at paid
    exact ⟨true,fun _=>six,by simpa using paidH,by simpa using paid⟩
  have cutCase : ∃ c,(c=0 ∨ (3≤c ∧ c≤W.card-H.card ∧ 3≤H.card)) ∧
      directed G H L≤crossLimit W.card c ∧ fee+3*c≤rowLimit W.card j := by
    rcases C13SixActiveDebit.paid M long brief W outside off with sparse|⟨c,clo,chi,hmin,paidCut,paidFee⟩
    · exact ⟨0,Or.inl rfl,by simpa [crossLimit] using sparse,by simpa using plain⟩
    exact ⟨c,Or.inr ⟨clo,lWidth ▸ chi,hmin⟩,
      by simpa [crossLimit,show c≠0 by omega] using paidCut,paidFee⟩
  obtain ⟨rich,validRich,inside,richFee⟩ := hCase
  obtain ⟨active,validCut,cut,cutFee⟩ := cutCase
  have feeBound : fee+debit active rich≤rowLimit W.card j := by
    unfold debit
    rcases le_total (3*active) (if rich then 18 else 0) with le|le
    · rwa [max_eq_right le]
    rwa [max_eq_left le]
  have cutoff := le_min crossSimple cut
  rw [lWidth] at cutoff
  have totalCap : G.edgeCountIn W.toList≤edgeLimit W.card H.card active rich := by
    unfold edgeLimit
    exact le_min wBound (by omega)
  change C13OddRimBudget.manuscriptFloor 47≤firstCost M.length H.card j+fee+G.edgeCountIn W.toList at dense
  have input : C13OddRimBudget.manuscriptFloor 47+debit active rich≤
      firstCost M.length H.card j+rowLimit W.card j+edgeLimit W.card H.card active rich := by omega
  have tested := table ⟨M.length,by omega⟩ long ⟨H.card,by omega⟩ (by change H.card≤40-M.length;omega)
    ⟨j,Nat.lt_succ_of_le (C13CliqueSixPathContacts.end_count M)⟩
    ⟨active,by rcases validCut with rfl|⟨_,cap,_⟩ <;> omega⟩ rich
    (by simpa only [←width] using validCut) validRich (by simpa only [←width] using input)
  change 40-M.length=29 ∧
    firstCost M.length H.card j+rowLimit (40-M.length) j+200≤C13OddRimBudget.manuscriptFloor 47 ∧
    firstCost M.length H.card j+(4*(40-M.length)+9-12)+edgeLimit (40-M.length) H.card active rich<
        C13OddRimBudget.manuscriptFloor 47 at tested
  rw [←width] at tested
  obtain ⟨exactSize,lower,upper⟩ := tested
  have many : 200≤G.edgeCountIn W.toList := by omega
  have loss := C13SixBipartiteBudget.paid M long W exactSize outside off avoid many
  change fee+12≤4*W.card+9 at loss
  omega

theorem excludes (G : Graph n) (size : n=47)
    (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount) (avoid : ¬G.ContainsCycle 13) (f : Fin 6 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (noSeven : ¬∃ g : Fin 7 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true)
    (M : Shortest G f 6) (brief : M.length≤13) : False := by
  classical
  have long := C13CliqueSixLongGeometry.length G f clique avoid M
  let K := cliqueSet f
  let R := Kᶜ
  let P := pathSet M
  let W := R\P
  let H := marked G f W
  let j := ends M
  have rOut (x : Fin n) (hx : x∈R) : x∉Set.range f := by simpa [R,K,in_clique] using hx
  have pR : P⊆R := by
    intro x hx
    apply Finset.mem_compl.mpr
    rintro inK
    obtain ⟨i,rfl⟩ := (in_path M x).mp hx
    exact M.route.exterior i ((in_clique f _).mp inK)
  have wR : W⊆R := Finset.sdiff_subset
  have out (x : Fin n) (hx : x∈W) : x∉Set.range f := rOut x (wR hx)
  have off (x : Fin n) (hx : x∈W) : x∉Set.range M.route.path.vertex :=
    fun touch=>(Finset.mem_sdiff.mp hx).2 ((in_path M x).mpr touch)
  have kSize : K.card=6 := by simp [K,cliqueSet]
  have rSize : R.card=n-6 := by simp [R,Finset.card_compl,kSize]
  have pSize : P.card=M.length+1 := by simp [P,pathSet]
  have apart : Disjoint P W := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have cover : P∪W=R := Finset.union_sdiff_of_subset pR
  have wSize : P.card+W.card=R.card := by rw [←Finset.card_union_of_disjoint apart,cover]
  have jRoom : j≤2 := C13CliqueSixPathContacts.end_count M
  have pEdges : G.edgeCountIn P.toList≤M.length+7 := C13CliqueSixLongRows.path_edges M long
  have pMarked : (marked G f P).card≤j := C13CliqueSixPathContacts.marked_ends M long
  have pLive : (P.filter (fun x=>0<(attachments G f x).card)).card≤
      if j=2 then 2 else if j=1 then 7 else 8 :=
    C13CliqueSixPathContacts.paid M long
  have attachP := (order47RowBill%) P (fun x hx=>C13CliqueSixShortBudget.att_cap G f clique noSeven (rOut x (pR hx)))
  have attachW := (order47RowBill%) W (fun x hx=>C13CliqueSixShortBudget.att_cap G f clique noSeven (out x hx))
  change (∑ x∈W,(attachments G f x).card)≤
    (W.filter (fun x=>0<(attachments G f x).card)).card+4*H.card at attachW
  have small := edges_cap G K
  rw [kSize] at small
  have kEdges : G.edgeCountIn K.toList≤15 := small.trans (by decide +kernel)
  have kR : Disjoint K R := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_compl.mp y) x)
  have full := (order47Split%) G K R kR
  rw [show K∪R=Finset.univ from Finset.union_compl _,symmetric G K R] at full
  have all : G.edgeCountIn (Finset.univ : Finset (Fin n)).toList=G.edgeCount := by
    rw [←Graph.edgeCountIn_finRange]
    exact G.edgeCountIn_perm ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr (by simp))
  have sumR : (∑ x∈R,(attachments G f x).card) =
      (∑ x∈P,(attachments G f x).card)+(∑ x∈W,(attachments G f x).card) := by rw [←cover,Finset.sum_union apart]
  rw [all,clique_cut G f R,sumR] at full
  have external := (order47Split%) G P W apart
  rw [cover,symmetric G P W,directed_rows] at external
  change G.edgeCountIn R.toList=G.edgeCountIn P.toList+G.edgeCountIn W.toList+
    (∑ z∈W,(row G (pathSet M) z).card) at external
  simp_rw [C13CliqueSixOffRows.row_count M] at external
  have totalEdge : G.edgeCount=G.edgeCountIn K.toList+G.edgeCountIn P.toList+
      G.edgeCountIn W.toList+(∑ x∈W,(C13CliqueSixOffRows.slots M x).card)+
      (∑ x∈P,(attachments G f x).card)+(∑ x∈W,(attachments G f x).card) := by
    rw [external] at full
    simpa only [Nat.add_assoc] using full
  have fee : (∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0)))=
      (∑ x∈W,(slots M x).card)+(W.filter (fun x=>0<(attachments G f x).card)).card := by
    simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
  have tally : G.edgeCount≤ firstCost M.length H.card j+
      (∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0)))+G.edgeCountIn W.toList := by
    rw [fee]
    unfold firstCost
    change (∑ x∈P,(attachments G f x).card)≤
      (P.filter (fun x=>0<(attachments G f x).card)).card+4*(marked G f P).card at attachP
    omega
  have floor : C13OddRimBudget.manuscriptFloor 47≤G.edgeCount := by simpa only [size] using dense
  exact closes M long brief W out off avoid (by omega) (floor.trans tally)

#print axioms excludes
end Erdos556External.C13SixOrder47Budget
