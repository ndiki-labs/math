module
public meta import Lean.PrivateName
import all C13SixChordCount
import all C13SixEndsDebit
import all C13SixMarkedReturnDebits
import all C13SixDenseThirtyMarks

/-! Christian Hissibini, private. When the actual exterior has
thirty vertices, only small marked sets and a single large size
survive the combined chord and path-return estimates. -/
namespace Erdos556External.C13SixThirtyProfiles

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueSixLongBudget C13CliqueSixLongRows C13CliqueSixOffRows
open C13CliqueNineShortBudget C13SixMarkedReturnDebits C13SixChordCount C13SixDenseThirtyMarks
open C13CliqueTenRowLedger (row directed_rows)
open C13CliqueSixPathContacts (ends)
open C12ShortCircumference (relation)
open C13PartitionEdgeLedger (directed symmetric)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "thirtyProfileSplit%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueNineLongBudget
    `Erdos556External.C13CliqueNineLongBudget.edge_split))
macro "thirtyProfileRowBill%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueSixLongBudget
    `Erdos556External.C13CliqueSixLongBudget.bill_attach))
macro "shortExteriorBudget%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixOrder47Budget name.getId))

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

private def fixed (p h j : Nat) (t : Fin 6) : Nat :=
  15+p+chordCap t+C13SixEndsDebit.cap p j+4*h

private abbrev rowLimit := (shortExteriorBudget% Erdos556External.C13SixOrder47Budget.rowLimit)
private abbrev cutLimit := (shortExteriorBudget% Erdos556External.C13SixOrder47Budget.crossLimit)

private def markedCap (h : Nat) (rich two four : Bool) : Nat :=
  min (if rich then 5*h/2 else 2*h)
    (min (if two then 5*h/2 else h/2) (if four then 5*h/2 else 3*h/2))

private def eLimit (u h active : Nat) (rich two four : Bool) : Nat :=
  let l := u-h
  min (cap u) (markedCap h rich two four+cap l+
    min (min (h*l) (cutLimit u active)) (if two then h*l else l))

def surviving (t : Fin 6) (h : Nat) : Prop :=
  h≤6 ∨ (h=7 ∧ t=4) ∨ (h=18 ∧ 2≤t.val ∧ t.val≤4)

instance (t : Fin 6) (h : Nat) : Decidable (surviving t h) := by unfold surviving;infer_instance

private theorem table :
    ∀ p : Fin 13,11≤p.val → ∀ h : Fin 31,∀ j : Fin 3,∀ t : Fin 6,
    ∀ active : Fin 31,∀ rich two four : Bool,
    (active.val=0 ∨ (3≤active.val ∧ active.val≤30-h.val ∧ 3≤h.val)) →
    (rich=true→6≤h.val) →
    C13OddRimBudget.manuscriptFloor (p.val+37)+max (3*active.val) (if rich then 18 else 0)≤
      fixed p.val h.val j.val t+rowLimit 30 j.val+eLimit 30 h.val active.val rich two four →
    C13OddRimBudget.manuscriptFloor (p.val+37)+markLoss t h.val+
        max (if two then lengthLoss t 2 else 0) (if four then lengthLoss t 4 else 0)≤
      fixed p.val h.val j.val t+(4*30+4)+eLimit 30 h.val active.val rich two four →
    surviving t h.val := by decide +kernel

private theorem sparseGoodTable : ∀ p : Fin 13,11≤p.val→∀ h : Fin 5,∀ j : Fin 3,∀ t : Fin 6,
    fixed p.val h.val j.val t+(4*30+4-12)+215<C13OddRimBudget.manuscriptFloor (p.val+37) := by decide +kernel

private def looseEdges (h active : Nat) : Nat :=
  5*h/2+cap (30-h)+min (h*(30-h)) (cutLimit 30 active)

private theorem denseGoodTable : ∀ p : Fin 13,11≤p.val→∀ h : Fin 31,∀ j : Fin 3,∀ t : Fin 6,
    surviving t h.val→∀ active : Fin 31,(active.val=0 ∨ (3≤active.val ∧ active.val≤30-h.val)) →
    ∀ i : Fin 3, 212≤looseEdges h.val active.val →
    fixed p.val h.val j.val t+min (looseEdges h.val active.val) (tierCeiling i)+
      min (rowLimit 30 j.val-3*active.val) (4*30+4-tierDebit i)<C13OddRimBudget.manuscriptFloor (p.val+37) := by
  decide +kernel

private theorem settles (M : Shortest G f 6) (long : 11≤M.length) (brief : M.length≤12)
    (W : Finset (Fin n)) (width : W.card=30)
    (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    (avoid : ¬G.ContainsCycle 13) (markedEnough : 3≤(marked G f W).card) (t : Fin 6)
    (chord : t=0 ∨ ∃ a c : Fin 5,a.val+c.val+1=t.val ∧ C13CliqueSixChordBudget.touch M long a c)
    (dense : C13OddRimBudget.manuscriptFloor (M.length+37)≤
      fixed M.length (marked G f W).card (ends M) t+
        (∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0)))+G.edgeCountIn W.toList) :
    surviving t (marked G f W).card ∧ G.edgeCountIn W.toList≤211 := by
  classical
  let H := marked G f W
  let L := W\H
  let j := ends M
  let fee := ∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0))
  let eH := G.edgeCountIn H.toList
  let eL := G.edgeCountIn L.toList
  let cut := directed G H L
  let e := G.edgeCountIn W.toList
  have hW : H⊆W := Finset.filter_subset _ _
  have fit := Finset.card_le_card hW
  have lSize : L.card=W.card-H.card := Finset.card_sdiff_of_subset hW
  have dis : Disjoint H L := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have cover : H∪L=W := Finset.union_sdiff_of_subset hW
  have split := (thirtyProfileSplit%) G H L dis
  rw [cover] at split
  change e=eH+eL+cut at split
  have cross : cut≤H.card*L.card := by
    unfold cut
    rw [directed_rows]
    exact (Finset.sum_le_sum (s:=H) (fun x (_ : x∈H)=>Finset.card_le_card
      (Finset.filter_subset (fun y=>G.adj x y=true) L))).trans_eq (by simp)
  have eBound : e≤cap W.card := C13CliqueSixRemainder.paid G W (by omega) avoid
  have light : eL≤cap L.card := C13CliqueSixRemainder.paid G L (by omega) avoid
  have rows : fee≤rowLimit W.card j := C13CliqueSixOffContacts.paid M long W out off
  have ⟨general,richness⟩ := C13SixRichDebit.paid M long W out off
  change eH≤5*H.card/2 at general
  obtain ⟨plain,second,fourth⟩ := C13SixMarkedReturnDebits.paid M long brief W out off t chord
  change fee+markLoss t H.card≤4*W.card+4 at plain
  have rc : ∃ rich : Bool,(rich=true→6≤H.card) ∧
      eH≤(if rich then 5*H.card/2 else 2*H.card) ∧
      fee+(if rich then 18 else 0)≤rowLimit W.card j := by
    rcases richness with paid|⟨six,paid⟩
    · exact ⟨false,by simp,paid,by simpa using rows⟩
    change fee+18≤rowLimit W.card j at paid
    exact ⟨true,fun _=>six,general,paid⟩
  have cc : ∃ active,(active=0 ∨ (3≤active ∧ active≤W.card-H.card ∧ 3≤H.card)) ∧
      cut≤cutLimit W.card active ∧ fee+3*active≤rowLimit W.card j := by
    rcases C13SixActiveDebit.paid M long (by omega) W out off with shallow|⟨c,clo,chi,hlo,cross,saved⟩
    · exact ⟨0,Or.inl rfl,shallow,by simpa using rows⟩
    refine ⟨c,Or.inr ⟨clo,lSize ▸ chi,hlo⟩,?_,saved⟩
    change cut≤(if c=0 then C13CliqueSixActiveCut.emptyCap W.card else 2*W.card+c-6)
    rwa [ite_eq_right (by omega : c≠0)]
  obtain ⟨rich,richValid,richEdge,richRows⟩ := rc
  obtain ⟨active,activeValid,coreCut,coreRows⟩ := cc
  have choiceTwo : ∃ two : Bool,eH≤(if two then 5*H.card/2 else H.card/2) ∧
      cut≤(if two then H.card*L.card else L.card) ∧
      fee+markLoss t H.card+(if two then lengthLoss t 2 else 0)≤4*W.card+4 := by
    rcases second with ⟨eMax,cMax⟩|⟨_,paid⟩
    · exact ⟨false,eMax,cMax,by simpa using plain⟩
    exact ⟨true,general,cross,paid⟩
  have choiceFour : ∃ four : Bool,eH≤(if four then 5*H.card/2 else 3*H.card/2) ∧
      fee+markLoss t H.card+(if four then lengthLoss t 4 else 0)≤4*W.card+4 := by
    rcases fourth with low|⟨_,paid⟩
    · exact ⟨false,low,by simpa using plain⟩
    exact ⟨true,general,paid⟩
  obtain ⟨two,twoEdges,twoCut,twoRows⟩ := choiceTwo
  obtain ⟨four,fourEdges,fourRows⟩ := choiceFour
  have bounds : e≤eLimit W.card H.card active rich two four := by
    have inner : eH≤markedCap H.card rich two four := le_min richEdge (le_min twoEdges fourEdges)
    have cCap := le_min (le_min cross coreCut) twoCut
    rw [lSize] at light cCap
    unfold eLimit
    exact le_min eBound (by omega)
  change C13OddRimBudget.manuscriptFloor (M.length+37)≤fixed M.length H.card j t+fee+e at dense
  have strongA : fee+max (3*active) (if rich then 18 else 0)≤rowLimit W.card j := by
    rcases le_total (3*active) (if rich then 18 else 0) with h|h
    · rwa [max_eq_right h]
    rwa [max_eq_left h]
  have strongB : fee+markLoss t H.card+max (if two then lengthLoss t 2 else 0)
      (if four then lengthLoss t 4 else 0)≤4*W.card+4 := by
    rcases le_total (if two then lengthLoss t 2 else 0) (if four then lengthLoss t 4 else 0) with h|h
    · rwa [max_eq_right h]
    rwa [max_eq_left h]
  have a : C13OddRimBudget.manuscriptFloor (M.length+37)+max (3*active) (if rich then 18 else 0)≤
      fixed M.length H.card j t+rowLimit W.card j+eLimit W.card H.card active rich two four := by omega
  have b : C13OddRimBudget.manuscriptFloor (M.length+37)+markLoss t H.card+
      max (if two then lengthLoss t 2 else 0) (if four then lengthLoss t 4 else 0)≤
      fixed M.length H.card j t+(4*W.card+4)+eLimit W.card H.card active rich two four := by omega
  have activeFits : active<31 := by rcases activeValid with rfl|⟨_,cap,_⟩ <;> omega
  have kept := table ⟨M.length,by omega⟩ long ⟨H.card,by omega⟩
    ⟨j,Nat.lt_succ_of_le (C13CliqueSixPathContacts.end_count M)⟩ t ⟨active,activeFits⟩ rich two four
    (by simpa only [←width] using activeValid) richValid (by simpa only [←width] using a)
    (by simpa only [←width] using b)

  change surviving t H.card at kept
  refine ⟨kept,?_⟩
  by_contra! bad
  have high : 212≤e := by change 211<e at bad;omega
  have priced := C13SixDenseThirtyMarks.paid M long W width out off avoid high markedEnough
  rcases priced with ⟨few,sparse⟩|large
  · have lost := C13SixDenseThirtyBudget.paid M long W width out off avoid high
    change fee+12≤4*W.card+4 at lost
    have test := sparseGoodTable ⟨M.length,by omega⟩ long ⟨H.card,by change H.card≤4 at few;omega⟩
      ⟨j,Nat.lt_succ_of_le (C13CliqueSixPathContacts.end_count M)⟩ t
    change fixed M.length H.card j t+(4*30+4-12)+215<C13OddRimBudget.manuscriptFloor (M.length+37) at test
    change e≤215 at sparse
    omega
  let i := tierOf e
  change fee+tierDebit i≤4*W.card+4 at large
  have loose : e≤looseEdges H.card active := by
    have cutPaid := le_min cross coreCut
    rw [lSize,width] at cutPaid light
    unfold looseEdges
    omega
  have e225 : e≤225 := by rw [width,show cap 30=225 by decide +kernel] at eBound;exact eBound
  have roof : e≤min (looseEdges H.card active) (tierCeiling i) :=
    le_min loose (tier_bound e225)
  have finalRows : fee≤min (rowLimit 30 j-3*active) (4*30+4-tierDebit i) := by rw [width] at coreRows large;omega
  have enough : 212≤looseEdges H.card active := high.trans loose
  have test := denseGoodTable ⟨M.length,by omega⟩ long ⟨H.card,by omega⟩
    ⟨j,Nat.lt_succ_of_le (C13CliqueSixPathContacts.end_count M)⟩ t kept ⟨active,activeFits⟩
    (by rcases activeValid with zer|⟨pos,lim,_⟩
        · exact Or.inl zer
        exact Or.inr ⟨pos,by simpa only [←width] using lim⟩) i enough
  change fixed M.length H.card j t+min (looseEdges H.card active) (tierCeiling i)+
    min (rowLimit 30 j-3*active) (4*30+4-tierDebit i)<C13OddRimBudget.manuscriptFloor (M.length+37) at test
  omega


theorem profiles (G : Graph n)
    (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount) (avoid : ¬G.ContainsCycle 13) (f : Fin 6 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (noSeven : ¬∃ g : Fin 7 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true)
    (M : Shortest G f 6) (brief : M.length≤12) (orders : n=M.length+37)
    (few : 3≤(marked G f ((cliqueSet f)ᶜ\pathSet M)).card) :
    let W := (cliqueSet f)ᶜ\pathSet M
    ∃ t : Fin 6,
      (t=0 ∨ ∃ a c : Fin 5,a.val+c.val+1=t.val ∧ C13CliqueSixChordBudget.touch M
        (C13CliqueSixLongGeometry.length G f clique avoid M) a c) ∧
      surviving t (marked G f W).card ∧ G.edgeCountIn W.toList≤211 := by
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
  have floorW : W.card=30 := by omega
  obtain ⟨t,pEdges,chords⟩ := C13SixChordCount.paid M long
  change G.edgeCountIn P.toList≤M.length+chordCap t at pEdges
  have endBudget := C13SixEndsDebit.paid M long avoid
    (fun x hx=>C13CliqueSixShortBudget.att_cap G f clique noSeven (rOut x (pR hx)))
  change (∑ x∈P,(attachments G f x).card)≤C13SixEndsDebit.cap M.length j at endBudget
  have attachW := (thirtyProfileRowBill%) W (fun x hx=>C13CliqueSixShortBudget.att_cap G f clique noSeven (out x hx))
  change (∑ x∈W,(attachments G f x).card)≤
    (W.filter (fun x=>0<(attachments G f x).card)).card+4*H.card at attachW
  have small := edges_cap G K
  rw [kSize] at small
  have kEdges : G.edgeCountIn K.toList≤15 := small.trans (by decide +kernel)
  have kR : Disjoint K R := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_compl.mp y) x)
  have full := (thirtyProfileSplit%) G K R kR
  rw [show K∪R=Finset.univ from Finset.union_compl _,symmetric G K R] at full
  have all : G.edgeCountIn (Finset.univ : Finset (Fin n)).toList=G.edgeCount := by
    rw [←Graph.edgeCountIn_finRange]
    exact G.edgeCountIn_perm ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr (by simp))
  have sumR : (∑ x∈R,(attachments G f x).card) =
      (∑ x∈P,(attachments G f x).card)+(∑ x∈W,(attachments G f x).card) := by rw [←cover,Finset.sum_union apart]
  rw [all,clique_cut G f R,sumR] at full
  have external := (thirtyProfileSplit%) G P W apart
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
  have tally : G.edgeCount≤ fixed M.length H.card j t+
      (∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0)))+G.edgeCountIn W.toList := by
    rw [fee]
    unfold fixed
    clear chords
    omega
  refine ⟨t,chords,?_⟩
  have density : C13OddRimBudget.manuscriptFloor (M.length+37)≤fixed M.length H.card j t+
      (∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0)))+G.edgeCountIn W.toList := by
    rw [←orders]
    exact dense.trans tally
  exact settles M long brief W floorW out off avoid few t chords density

#print axioms profiles
end Erdos556External.C13SixThirtyProfiles
