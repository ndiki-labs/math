module
public meta import Lean.PrivateName
import all C13SixOrder47Budget
import all C13SixDenseThirtyBudget

/-! Christian Hissibini, private. A six-clique at orders 48 and 49
has an exterior of at least thirty vertices. If the exterior contains
exactly thirty vertices, at least three have multiple clique attachments. -/
namespace Erdos556External.C13SixLaterFrontierBudget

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

macro "laterSixSplit%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueNineLongBudget
    `Erdos556External.C13CliqueNineLongBudget.edge_split))
macro "laterSixRowBill%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueSixLongBudget
    `Erdos556External.C13CliqueSixLongBudget.bill_attach))

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

macro "earlierSixBudget%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixOrder47Budget name.getId))

private abbrev firstCost := (earlierSixBudget% Erdos556External.C13SixOrder47Budget.firstCost)
private abbrev rowLimit := (earlierSixBudget% Erdos556External.C13SixOrder47Budget.rowLimit)
private abbrev debit := (earlierSixBudget% Erdos556External.C13SixOrder47Budget.debit)
private abbrev crossLimit := (earlierSixBudget% Erdos556External.C13SixOrder47Budget.crossLimit)
private abbrev edgeLimit := (earlierSixBudget% Erdos556External.C13SixOrder47Budget.edgeLimit)

private theorem shortTable : ∀ b : Fin 2,∀ p : Fin 14, 11≤p.val →
  let n := 48+b.val
  let u := n-7-p.val
  u≤29 →
  ∀ h : Fin 30,h.val≤u → ∀ j : Fin 3,∀ active : Fin 30,∀ rich : Bool,
    (active.val=0 ∨ (3≤active.val ∧ active.val≤u-h.val ∧ 3≤h.val)) →
    (rich=true → 6≤h.val) →
    C13OddRimBudget.manuscriptFloor n+debit active.val rich ≤
      firstCost p.val h.val j.val+rowLimit u j.val+edgeLimit u h.val active.val rich →
    u=29 ∧ firstCost p.val h.val j.val+rowLimit u j.val+200≤C13OddRimBudget.manuscriptFloor n ∧
      firstCost p.val h.val j.val+(4*u+9-12)+edgeLimit u h.val active.val rich<
        C13OddRimBudget.manuscriptFloor n := by decide +kernel

private theorem fewTable : ∀ b : Fin 2,∀ p : Fin 14,11≤p.val → 48+b.val-7-p.val=30 →
    ∀ h j : Fin 3,
    firstCost p.val h.val j.val+4*30+4+212≤C13OddRimBudget.manuscriptFloor (48+b.val) ∧
    firstCost p.val h.val j.val+(4*30+4-12)+cap 30<C13OddRimBudget.manuscriptFloor (48+b.val) := by
  decide +kernel

private theorem closes (M : Shortest G f 6) (long : 11≤M.length) (brief : M.length≤13)
    (lo : 48≤n) (hi : n≤49) (W : Finset (Fin n)) (outside : ∀ x∈W,x∉Set.range f)
    (off : ∀ x∈W,x∉Set.range M.route.path.vertex) (avoid : ¬G.ContainsCycle 13)
    (width : W.card=n-7-M.length)
    (dense : C13OddRimBudget.manuscriptFloor n ≤
      firstCost M.length (marked G f W).card (ends M)+
        (∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0)))+G.edgeCountIn W.toList) :
    30≤W.card ∧ (W.card=30→3≤(marked G f W).card) := by
  classical
  let H := marked G f W
  let L := W\H
  let j := ends M
  let fee := ∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0))
  let b : Fin 2 := ⟨n-48,by omega⟩
  have number : 48+b.val=n := by change 48+(n-48)=n;omega
  have jBound : j<3 := Nat.lt_succ_of_le (C13CliqueSixPathContacts.end_count M)
  have pBound : M.length<14 := by omega
  refine ⟨?_,?_⟩
  · by_contra! small
    have small : W.card≤29 := by omega
    have sub : H⊆W := Finset.filter_subset _ _
    have fit := Finset.card_le_card sub
    have lWidth : L.card=W.card-H.card := Finset.card_sdiff_of_subset sub
    have apart : Disjoint H L := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
    have cover : H∪L=W := Finset.union_sdiff_of_subset sub
    have decomp := (laterSixSplit%) G H L apart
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
      · exact ⟨0,Or.inl rfl,sparse,by simpa using plain⟩
      exact ⟨c,Or.inr ⟨clo,lWidth ▸ chi,hmin⟩,
        by
          change directed G H L≤(if c=0 then C13CliqueSixActiveCut.emptyCap W.card else 2*W.card+c-6)
          rwa [if_neg (by omega : c≠0)],paidFee⟩
    obtain ⟨rich,validRich,inside,richFee⟩ := hCase
    obtain ⟨active,validCut,cut,cutFee⟩ := cutCase
    have feeBound : fee+debit active rich≤rowLimit W.card j := by
      change fee+max (3*active) (if rich then 18 else 0)≤rowLimit W.card j
      rcases le_total (3*active) (if rich then 18 else 0) with le|le
      · rwa [max_eq_right le]
      rwa [max_eq_left le]
    have cutoff := le_min crossSimple cut
    rw [lWidth] at cutoff
    have totalCap : G.edgeCountIn W.toList≤edgeLimit W.card H.card active rich := by
      change G.edgeCountIn W.toList≤min (cap W.card)
        ((if rich then 5*H.card/2 else 2*H.card)+cap (W.card-H.card)+min (H.card*(W.card-H.card)) (crossLimit W.card active))
      exact le_min wBound (by omega)
    change C13OddRimBudget.manuscriptFloor n≤firstCost M.length H.card j+fee+G.edgeCountIn W.toList at dense
    have input : C13OddRimBudget.manuscriptFloor n+debit active rich≤
        firstCost M.length H.card j+rowLimit W.card j+edgeLimit W.card H.card active rich := by omega
    have width' : 48+b.val-7-M.length=W.card := by rw [number,width]
    have tested := shortTable b ⟨M.length,pBound⟩ long (by rw [width'];exact small)
      ⟨H.card,by omega⟩ (by change H.card≤48+b.val-7-M.length;rw [width'];exact fit)
      ⟨j,jBound⟩ ⟨active,by rcases validCut with rfl|⟨_,cap,_⟩ <;> omega⟩ rich
      (by simpa only [width'] using validCut) validRich (by
        change C13OddRimBudget.manuscriptFloor (48+b.val)+debit active rich≤
          firstCost M.length H.card j+rowLimit (48+b.val-7-M.length) j+
            edgeLimit (48+b.val-7-M.length) H.card active rich
        rwa [width',number])
    change (48+b.val-7-M.length)=29 ∧
      firstCost M.length H.card j+rowLimit (48+b.val-7-M.length) j+200≤C13OddRimBudget.manuscriptFloor (48+b.val) ∧
      firstCost M.length H.card j+(4*(48+b.val-7-M.length)+9-12)+edgeLimit (48+b.val-7-M.length) H.card active rich<
          C13OddRimBudget.manuscriptFloor (48+b.val) at tested
    rw [width',number] at tested
    obtain ⟨exactSize,lower,upper⟩ := tested
    have many : 200≤G.edgeCountIn W.toList := by omega
    have loss := C13SixBipartiteBudget.paid M long W exactSize outside off avoid many
    change fee+12≤4*W.card+9 at loss
    omega
  intro thirty
  by_contra! few
  change H.card<3 at few
  have tested := fewTable b ⟨M.length,pBound⟩ long (by rw [number,←width];exact thirty)
    ⟨H.card,few⟩ ⟨j,jBound⟩
  change firstCost M.length H.card j+4*30+4+212≤C13OddRimBudget.manuscriptFloor (48+b.val) ∧
    firstCost M.length H.card j+(4*30+4-12)+cap 30<C13OddRimBudget.manuscriptFloor (48+b.val) at tested
  rw [number,←thirty] at tested
  have excess := C13SixFourExcess.paid M long W outside off
  have raw : fee≤4*W.card+4 := by
    have sum : fee=(∑ x∈W,(slots M x).card)+(W.filter (fun x=>0<(attachments G f x).card)).card := by
      unfold fee
      simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
    rw [sum]
    have fit := Finset.card_le_card (Finset.filter_subset (fun x=>0<(attachments G f x).card) W)
    omega
  change C13OddRimBudget.manuscriptFloor n≤firstCost M.length H.card j+fee+G.edgeCountIn W.toList at dense
  have threshold : 212≤G.edgeCountIn W.toList := by omega
  have saved := C13SixDenseThirtyBudget.paid M long W thirty outside off avoid threshold
  change fee+12≤4*W.card+4 at saved
  have maxEdges : G.edgeCountIn W.toList≤cap W.card :=
    C13CliqueSixRemainder.paid G W (by omega) avoid
  omega

theorem exterior (G : Graph n) (lo : 48≤n) (hi : n≤49)
    (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount) (avoid : ¬G.ContainsCycle 13) (f : Fin 6 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (noSeven : ¬∃ g : Fin 7 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true)
    (M : Shortest G f 6) (brief : M.length≤13) :
    let W := (cliqueSet f)ᶜ\pathSet M
    M.length≤n-37 ∧ (M.length=n-37→3≤(marked G f W).card) := by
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
  have attachP := (laterSixRowBill%) P (fun x hx=>C13CliqueSixShortBudget.att_cap G f clique noSeven (rOut x (pR hx)))
  have attachW := (laterSixRowBill%) W (fun x hx=>C13CliqueSixShortBudget.att_cap G f clique noSeven (out x hx))
  change (∑ x∈W,(attachments G f x).card)≤
    (W.filter (fun x=>0<(attachments G f x).card)).card+4*H.card at attachW
  have small := edges_cap G K
  rw [kSize] at small
  have kEdges : G.edgeCountIn K.toList≤15 := small.trans (by decide +kernel)
  have kR : Disjoint K R := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_compl.mp y) x)
  have full := (laterSixSplit%) G K R kR
  rw [show K∪R=Finset.univ from Finset.union_compl _,symmetric G K R] at full
  have all : G.edgeCountIn (Finset.univ : Finset (Fin n)).toList=G.edgeCount := by
    rw [←Graph.edgeCountIn_finRange]
    exact G.edgeCountIn_perm ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr (by simp))
  have sumR : (∑ x∈R,(attachments G f x).card) =
      (∑ x∈P,(attachments G f x).card)+(∑ x∈W,(attachments G f x).card) := by rw [←cover,Finset.sum_union apart]
  rw [all,clique_cut G f R,sumR] at full
  have external := (laterSixSplit%) G P W apart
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
    rw [show firstCost M.length H.card j=
      22+M.length+(if j=2 then 2 else if j=1 then 7 else 8)+4*(H.card+j) from rfl]
    change (∑ x∈P,(attachments G f x).card)≤
      (P.filter (fun x=>0<(attachments G f x).card)).card+4*(marked G f P).card at attachP
    omega
  have floorW : W.card=n-7-M.length := by omega
  have reduced := closes M long brief lo hi W out off avoid floorW (dense.trans tally)
  exact ⟨by omega,fun size=>reduced.2 (by omega)⟩

#print axioms exterior
end Erdos556External.C13SixLaterFrontierBudget
