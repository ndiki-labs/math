module
public meta import Lean.PrivateName
import all C13SixThirtyProfiles
import all C13SixSevenMarkedFourEnds
import all C13TwelveWithoutSeven

/-! Christian Hissibini, private. Discharge the marked sets of size
seven and eighteen in the thirty-vertex exterior. The first case
supplies a third four-edge endpoint. In the second, the twelve light
vertices have at most sixty edges because the real block has no K7. -/
namespace Erdos556External.C13SixHighMarked

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueSixLongBudget C13CliqueSixLongRows C13CliqueSixOffRows
open C13CliqueNineShortBudget C13SixMarkedReturnDebits C13SixChordCount
open C13CliqueTenRowLedger (row directed_rows)
open C13CliqueSixPathContacts (ends)
open C12ShortCircumference (relation)
open C13PartitionEdgeLedger (directed symmetric)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "highMarkBudget%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixThirtyProfiles name.getId))
macro "highMarkOldBudget%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixOrder47Budget name.getId))
macro "highMarkSplit%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueNineLongBudget
    `Erdos556External.C13CliqueNineLongBudget.edge_split))
macro "highMarkRowBill%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueSixLongBudget
    `Erdos556External.C13CliqueSixLongBudget.bill_attach))

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

private abbrev fixed := (highMarkBudget% Erdos556External.C13SixThirtyProfiles.fixed)
private abbrev markedCap := (highMarkBudget% Erdos556External.C13SixThirtyProfiles.markedCap)
private abbrev rowLimit := (highMarkOldBudget% Erdos556External.C13SixOrder47Budget.rowLimit)
private abbrev crossLimit := (highMarkOldBudget% Erdos556External.C13SixOrder47Budget.crossLimit)

private def lossFour (h : Nat) (t : Fin 6) : Nat := if h=7 then 9 else lengthLoss t 4

private def lightLimit (h l : Nat) : Nat := if h=18 then 60 else cap l

private def upper (h active : Nat) (rich two four : Bool) : Nat :=
  let l := 30-h
  min 211 (markedCap h rich two four+lightLimit h l+
    min (min (h*l) (crossLimit 30 active)) (if two then h*l else l))

private theorem arithmetic : ∀ p : Fin 13,11≤p.val→∀ h : Fin 19,7≤h.val→∀ j : Fin 3,∀ t : Fin 6,
    C13SixThirtyProfiles.surviving t h.val→
    ∀ active : Fin 31,∀ rich two four : Bool,
    (active.val=0 ∨ (3≤active.val ∧ active.val≤30-h.val ∧ 3≤h.val)) →
    C13OddRimBudget.manuscriptFloor (p.val+37)+max (3*active.val) (if rich then 18 else 0)≤
      fixed p.val h.val j.val t+rowLimit 30 j.val+upper h.val active.val rich two four →
    C13OddRimBudget.manuscriptFloor (p.val+37)+
      max (if two then lengthLoss t 2 else 0) (if four then lossFour h.val t else 0)≤
      fixed p.val h.val j.val t+(4*30+4)+upper h.val active.val rich two four → False := by decide +kernel

private theorem three_debit (M : Shortest G f 6) (long : 11≤M.length) (brief : M.length≤12)
    (W : Finset (Fin n)) (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    (a c : Fin 5) (shape : a.val+c.val=3) (edge : C13CliqueSixChordBudget.touch M long a c)
    (seven : (marked G f W).card=7) (dense : 10<G.edgeCountIn (marked G f W).toList) :
    (∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0)))+9≤4*W.card+4 := by
  classical
  let H := marked G f W
  obtain ⟨x,y,z,xy,xz,yz,paths⟩ := C13SixSevenMarkedFourEnds.third G H seven dense
  let A : Finset (Fin n) := {x,y,z}
  have size : A.card=3 := by simp [A,xy,xz,yz]
  have hW : H⊆W := Finset.filter_subset _ _
  have zero (v : Fin n) (hv : v∈A) : v∈W ∧ (slots M v).card=0 := by
    obtain ⟨u,⟨P⟩⟩ := paths v hv
    let lift : On (relation G) 4 v u (↑W : Set (Fin n)) :=
      ⟨P.path,fun j=>hW (P.contained j)⟩
    obtain ⟨_,chord⟩ := C13SixChordRowLimits.paid M long brief out off 4 (tail_mem P) lift
    have small := chord a c (by omega) edge
    change (slots M v).card≤C13SixChordRowLimits.contactCap (a.val+c.val+1) 4 at small
    rw [shape,show C13SixChordRowLimits.contactCap (3+1) 4=0 by decide +kernel] at small
    exact ⟨head_mem lift,by omega⟩
  let R := W\A
  have sub : A⊆W := fun v hv=>(zero v hv).1
  have apart : Disjoint A R := Finset.disjoint_left.mpr (fun _ hx hy=>(Finset.mem_sdiff.mp hy).2 hx)
  have cover : A∪R=W := Finset.union_sdiff_of_subset sub
  have count := Finset.card_union_of_disjoint apart
  rw [cover,size] at count
  have balanced : (∑ v∈W,(slots M v).card)=(∑ v∈R,(slots M v).card) := by
    rw [←cover,Finset.sum_union apart,Finset.sum_eq_zero (fun v hv=>(zero v hv).2),Nat.zero_add]
  have rim := C13SixFourExcess.paid M long R (fun v hv=>out v (Finset.mem_sdiff.mp hv).1)
    (fun v hv=>off v (Finset.mem_sdiff.mp hv).1)
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
  change (∑ v∈W,(slots M v).card)+(W.filter (fun v=>0<(attachments G f v).card)).card+9≤4*W.card+4
  have alive := Finset.card_le_card (Finset.filter_subset (fun v=>0<(attachments G f v).card) W)
  omega

private theorem lowMarks (M : Shortest G f 6) (long : 11≤M.length) (brief : M.length≤12)
    (W : Finset (Fin n)) (width : W.card=30)
    (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    (avoid : ¬G.ContainsCycle 13) (t : Fin 6)
    (markedEnough : 3≤(marked G f W).card)
    (noSeven : ¬∃ f : Fin 7 ↪ Fin n,∀ i j,i≠j→G.adj (f i) (f j)=true)
    (chord : t=0 ∨ ∃ a c : Fin 5,a.val+c.val+1=t.val ∧ C13CliqueSixChordBudget.touch M long a c)
    (dense : C13OddRimBudget.manuscriptFloor (M.length+37)≤
      fixed M.length (marked G f W).card (ends M) t+
        (∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0)))+G.edgeCountIn W.toList) :
    (marked G f W).card≤6 := by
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
  have split := (highMarkSplit%) G H L dis
  rw [cover] at split
  change e=eH+eL+cut at split
  have cross : cut≤H.card*L.card := by
    unfold cut
    rw [directed_rows]
    exact (Finset.sum_le_sum (s:=H) (fun x (_ : x∈H)=>Finset.card_le_card
      (Finset.filter_subset (fun y=>G.adj x y=true) L))).trans_eq (by simp)
  have known := (highMarkBudget% Erdos556External.C13SixThirtyProfiles.settles) M long brief W width out off avoid markedEnough t chord dense
  change C13SixThirtyProfiles.surviving t H.card ∧ e≤211 at known
  obtain ⟨kept,eBound⟩ := known
  change H.card≤6
  by_contra! tooMany
  have highMarks : (H.card=7 ∧ t=4) ∨ (H.card=18 ∧ 2≤t.val ∧ t.val≤4) := by
    rcases kept with excluded|valid
    · omega
    exact valid
  have roomH : H.card<19 := by rcases highMarks with ⟨h,_⟩|⟨h,_,_⟩ <;> omega
  have normal : eL≤lightLimit H.card L.card := by
    by_cases exceptional : H.card=18
    · rw [lightLimit,ite_eq_left exceptional]
      exact C13TwelveWithoutSeven.paid G L (by omega) noSeven
    rw [lightLimit,ite_eq_right exceptional]
    exact C13CliqueSixRemainder.paid G L (by omega) avoid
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
      cut≤crossLimit W.card active ∧ fee+3*active≤rowLimit W.card j := by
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
      fee+(if four then lossFour H.card t else 0)≤4*W.card+4 := by
    by_cases seven : H.card=7
    · by_cases crowded : 10<eH
      · have wide : t=4 := by rcases highMarks with ⟨_,eq⟩|⟨h,_,_⟩;exact eq;omega
        have actual : ∃ a c : Fin 5,a.val+c.val=3 ∧ C13CliqueSixChordBudget.touch M long a c := by
          rcases chord with none|⟨a,c,eq,touch⟩
          · rw [wide] at none
            cases none
          have num : t.val=4 := congrArg Fin.val wide
          exact ⟨a,c,by omega,touch⟩
        obtain ⟨a,c,size,touch⟩ := actual
        have charged := three_debit M long brief W out off a c size touch seven crowded
        change fee+9≤4*W.card+4 at charged
        exact ⟨true,general,by simpa [lossFour,seven] using charged⟩
      refine ⟨false,by simp only [Bool.false_eq_true,ite_false];omega,?_⟩
      simp only [Bool.false_eq_true,ite_false,Nat.add_zero]
      omega
    rcases fourth with low|⟨_,paid⟩
    · refine ⟨false,low,?_⟩
      simp only [Bool.false_eq_true,ite_false,Nat.add_zero]
      omega
    refine ⟨true,general,?_⟩
    change fee+markLoss t H.card+lengthLoss t 4≤4*W.card+4 at paid
    simp only [lossFour,seven,ite_false,ite_true]
    omega
  obtain ⟨two,twoEdges,twoCut,twoRows⟩ := choiceTwo
  obtain ⟨four,fourEdges,fourRows⟩ := choiceFour
  have bounds : e≤upper H.card active rich two four := by
    have inner : eH≤markedCap H.card rich two four := le_min richEdge (le_min twoEdges fourEdges)
    have cCap := le_min (le_min cross coreCut) twoCut
    rw [lSize,width] at normal cCap
    unfold upper
    exact le_min eBound (by omega)
  change C13OddRimBudget.manuscriptFloor (M.length+37)≤fixed M.length H.card j t+fee+e at dense
  have strongA : fee+max (3*active) (if rich then 18 else 0)≤rowLimit W.card j := by
    rcases le_total (3*active) (if rich then 18 else 0) with h|h
    · rwa [max_eq_right h]
    rwa [max_eq_left h]
  change fee+markLoss t H.card+(if two then lengthLoss t 2 else 0)≤4*W.card+4 at twoRows
  have strongB : fee+max (if two then lengthLoss t 2 else 0)
      (if four then lossFour H.card t else 0)≤4*W.card+4 := by
    rcases le_total (if two then lengthLoss t 2 else 0) (if four then lossFour H.card t else 0) with h|h
    · rwa [max_eq_right h]
    rw [max_eq_left h]
    omega
  have a : C13OddRimBudget.manuscriptFloor (M.length+37)+max (3*active) (if rich then 18 else 0)≤
      fixed M.length H.card j t+rowLimit W.card j+upper H.card active rich two four := by omega
  have b : C13OddRimBudget.manuscriptFloor (M.length+37)+
      max (if two then lengthLoss t 2 else 0) (if four then lossFour H.card t else 0)≤
      fixed M.length H.card j t+(4*W.card+4)+upper H.card active rich two four := by omega
  have activeFits : active<31 := by rcases activeValid with rfl|⟨_,cap,_⟩ <;> omega
  exact arithmetic ⟨M.length,by omega⟩ long ⟨H.card,roomH⟩ tooMany
    ⟨j,Nat.lt_succ_of_le (C13CliqueSixPathContacts.end_count M)⟩ t kept ⟨active,activeFits⟩ rich two four
    (by simpa only [←width] using activeValid) (by simpa only [←width] using a)
    (by simpa only [←width] using b)


theorem profiles (G : Graph n)
    (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount) (avoid : ¬G.ContainsCycle 13) (f : Fin 6 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (noSeven : ¬∃ g : Fin 7 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true)
    (M : Shortest G f 6) (brief : M.length≤12) (orders : n=M.length+37)
    (few : 3≤(marked G f ((cliqueSet f)ᶜ\pathSet M)).card) :
    (marked G f ((cliqueSet f)ᶜ\pathSet M)).card≤6 := by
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
  have attachW := (highMarkRowBill%) W (fun x hx=>C13CliqueSixShortBudget.att_cap G f clique noSeven (out x hx))
  change (∑ x∈W,(attachments G f x).card)≤
    (W.filter (fun x=>0<(attachments G f x).card)).card+4*H.card at attachW
  have small := edges_cap G K
  rw [kSize] at small
  have kEdges : G.edgeCountIn K.toList≤15 := small.trans (by decide +kernel)
  have kR : Disjoint K R := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_compl.mp y) x)
  have full := (highMarkSplit%) G K R kR
  rw [show K∪R=Finset.univ from Finset.union_compl _,symmetric G K R] at full
  have all : G.edgeCountIn (Finset.univ : Finset (Fin n)).toList=G.edgeCount := by
    rw [←Graph.edgeCountIn_finRange]
    exact G.edgeCountIn_perm ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr (by simp))
  have sumR : (∑ x∈R,(attachments G f x).card) =
      (∑ x∈P,(attachments G f x).card)+(∑ x∈W,(attachments G f x).card) := by rw [←cover,Finset.sum_union apart]
  rw [all,clique_cut G f R,sumR] at full
  have external := (highMarkSplit%) G P W apart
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
    change G.edgeCount≤15+M.length+chordCap t+C13SixEndsDebit.cap M.length j+4*H.card+
      ((∑ x∈W,(slots M x).card)+(W.filter (fun x=>0<(attachments G f x).card)).card)+G.edgeCountIn W.toList
    clear chords
    omega
  have density : C13OddRimBudget.manuscriptFloor (M.length+37)≤fixed M.length H.card j t+
      (∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0)))+G.edgeCountIn W.toList := by
    rw [←orders]
    exact dense.trans tally
  exact lowMarks M long brief W floorW out off avoid t few noSeven chords density

#print axioms profiles
end Erdos556External.C13SixHighMarked
