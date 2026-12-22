module
public meta import Lean.PrivateName
import all C13SixLightCoreReturns
import all C13SixThirtyFastArithmetic

/-! Christian Hissibini, private. Exclude the thirty-vertex exterior
of the actual six-clique return. Short light-side returns from its
6-core pay the remaining profiles. In the final profile the marked
and light endpoints are disjoint and their charges add. -/
namespace Erdos556External.C13SixThirtyExcluded

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueSixLongBudget C13CliqueSixLongRows C13CliqueSixOffRows
open C13CliqueNineShortBudget C13SixMarkedReturnDebits C13SixChordCount C13SixChordRowLimits
open C13SixLightCoreReturns C13SixThirtyFastArithmetic
open C13CliqueTenRowLedger (row directed_rows)
open C13CliqueSixPathContacts (ends)
open C12ShortCircumference (relation)
open C13PartitionEdgeLedger (directed symmetric)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "closingThirtySplit%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueNineLongBudget
    `Erdos556External.C13CliqueNineLongBudget.edge_split))
macro "closingThirtyRowBill%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueSixLongBudget
    `Erdos556External.C13CliqueSixLongBudget.bill_attach))

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

private noncomputable def fee (M : Shortest G f 6) (W : Finset (Fin n)) : Nat :=
  ∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0))

private theorem pay_family (M : Shortest G f 6) (long : 11≤M.length) (W Z : Finset (Fin n))
    (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    (inside : Z⊆W) (b : Nat) (quiet : ∀ x∈Z,(slots M x).card≤b) :
    fee M W+(3-b)*Z.card≤4*W.card+4 := by
  classical
  let U := W.filter (fun x=>0<(attachments G f x).card)
  have countU : U.card≤W.card := Finset.card_le_card (Finset.filter_subset _ _)
  have exactFee : fee M W=(∑ x∈W,(slots M x).card)+U.card := by
    unfold fee
    simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
    rfl
  by_cases large : 3≤b
  · rw [Nat.sub_eq_zero_of_le large,Nat.zero_mul,Nat.add_zero,exactFee]
    have pay := C13SixFourExcess.paid M long W out off
    omega
  let R := W\Z
  have apart : Disjoint Z R := Finset.disjoint_left.mpr (fun _ hv hr=>(Finset.mem_sdiff.mp hr).2 hv)
  have cover : Z∪R=W := Finset.union_sdiff_of_subset inside
  have count := Finset.card_union_of_disjoint apart
  rw [cover] at count
  have charges := Finset.sum_le_sum (s:=Z) quiet
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at charges
  have rest := C13SixFourExcess.paid M long R (fun x hx=>out x (Finset.mem_sdiff.mp hx).1)
    (fun x hx=>off x (Finset.mem_sdiff.mp hx).1)
  have total : (∑ x∈W,(slots M x).card)=(∑ x∈Z,(slots M x).card)+(∑ x∈R,(slots M x).card) := by
    rw [←Finset.sum_union apart,cover]
  have pair : (3-b)*Z.card+b*Z.card=3*Z.card := by
    rw [←Nat.add_mul,show 3-b+b=3 by omega]
  rw [exactFee]
  omega

private theorem absorbLight (M : Shortest G f 6) (long : 11≤M.length) (brief : M.length≤12)
    (W : Finset (Fin n)) (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    (t : Fin 6) (chord : t=0 ∨ ∃ a c : Fin 5,a.val+c.val+1=t.val ∧ C13CliqueSixChordBudget.touch M long a c)
    (D : Core G (W\marked G f W) 6)
    (live : (marked G f W).card*((W\marked G f W).card-D.vertices.card)<
      directed G (marked G f W) (W\marked G f W)) :
    fee M W+lightLoss t≤4*W.card+4 := by
  have pay (k : Fin 5) (low : 2≤k.val) :
      fee M W+(8-k.val)*(3-contactCap t.val k.val)≤4*W.card+4 := by
    have kFit := k.isLt
    obtain ⟨A,sub,count,ends⟩ := endpoints M W D live k low (by omega)
    have bounds (x : Fin n) (hx : x∈A) : (slots M x).card≤contactCap t.val k.val := by
      obtain ⟨y,yMark,⟨P⟩⟩ := ends x hx
      obtain ⟨bare,withChord⟩ := C13SixChordRowLimits.paid M long brief out off k yMark P
      rcases chord with rfl|⟨a,c,eq,edge⟩
      · exact bare
      have room : a.val+c.val≤4 := by have := t.isLt;omega
      exact eq ▸ withChord a c room edge
    have actual := pay_family M long W A out off (sub.trans Finset.sdiff_subset) _ bounds
    have more : 8-k.val≤A.card := by omega
    have charged := Nat.mul_le_mul_right (3-contactCap t.val k.val) more
    rw [Nat.mul_comm A.card] at charged
    omega
  have two := pay 2 (by decide)
  have three := pay 3 (by decide)
  have four := pay 4 (by decide)
  change fee M W+6*(3-contactCap t.val 2)≤4*W.card+4 at two
  change fee M W+5*(3-contactCap t.val 3)≤4*W.card+4 at three
  change fee M W+4*(3-contactCap t.val 4)≤4*W.card+4 at four
  unfold lightLoss
  omega

private theorem last_family (M : Shortest G f 6) (long : 11≤M.length) (brief : M.length≤12)
    (W : Finset (Fin n)) (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    (D : Core G (W\marked G f W) 6)
    (live : (marked G f W).card*((W\marked G f W).card-D.vertices.card)<
      directed G (marked G f W) (W\marked G f W))
    (six : (marked G f W).card=6) (rich : 9<G.edgeCountIn (marked G f W).toList) :
    fee M W+6≤4*W.card+4 := by
  classical
  let H := marked G f W
  let L := W\H
  have hW : H⊆W := Finset.filter_subset _ _
  have found : ∃ x y,Nonempty (On (relation G) 4 x y (↑H : Set (Fin n))) := by
    by_contra absent
    have free : C13SixFourWalkBound.Free G H := fun x y h=>absent ⟨x,y,h⟩
    have bound := C13SixFourWalkBound.paid G H free
    change H.card=6 at six
    change 9<G.edgeCountIn H.toList at rich
    omega
  obtain ⟨x,y,⟨Q⟩⟩ := found
  have xH : x∈H := head_mem Q
  have yH : y∈H := tail_mem Q
  let Q' : On (relation G) 4 x y (↑W : Set (Fin n)) :=
    ⟨Q.path,fun i=>hW (Q.contained i)⟩
  let back : On (relation G) 4 y x (↑W : Set (Fin n)) :=
    ⟨Q.path.reverse,fun i=>hW (show Q.path.vertex i.rev∈H from Q.contained i.rev)⟩
  have countX := (C13SixChordRowLimits.paid M long brief out off 4 yH Q').1
  have countY := (C13SixChordRowLimits.paid M long brief out off 4 xH back).1
  have ne : x≠y := by
    intro eq
    have ix := congrArg Fin.val (Q.path.injective (Q.path.first.trans (eq.trans Q.path.last.symm)))
    change 0=4 at ix
    omega
  obtain ⟨A,aSub,aCount,aPaths⟩ := endpoints M W D live 4 (by decide) (by decide)
  let B : Finset (Fin n) := {x,y}
  have bSub : B⊆H := Finset.insert_subset_iff.mpr ⟨xH,Finset.singleton_subset_iff.mpr yH⟩
  have sep : Disjoint A B := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp (aSub a)).2 (bSub b))
  have both := Finset.card_union_of_disjoint sep
  have bCount : B.card=2 := Finset.card_pair ne
  have sixRows : 6≤(A∪B).card := by change 4≤A.card at aCount;omega
  have rowBound (v : Fin n) (hv : v∈A∪B) : (slots M v).card≤2 := by
    rcases Finset.mem_union.mp hv with a|b
    · obtain ⟨y',markedY,⟨path⟩⟩ := aPaths v a
      exact (C13SixChordRowLimits.paid M long brief out off 4 markedY path).1
    have whereV : v=x∨v=y := by simpa [B] using b
    rcases whereV with rfl|rfl
    · exact countX
    exact countY
  have paid := pay_family M long W (A∪B) out off
    (Finset.union_subset (aSub.trans Finset.sdiff_subset) (bSub.trans hW)) 2 rowBound
  omega

private theorem impossible (M : Shortest G f 6) (long : 11≤M.length) (brief : M.length≤12)
    (W : Finset (Fin n)) (width : W.card=30)
    (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    (avoid : ¬G.ContainsCycle 13)
    (enough : 3≤(marked G f W).card) (few : (marked G f W).card≤6) (capW : G.edgeCountIn W.toList≤211)
    (t : Fin 6)
    (chord : t=0 ∨ ∃ a c : Fin 5,a.val+c.val+1=t.val ∧ C13CliqueSixChordBudget.touch M long a c)
    (dense : C13OddRimBudget.manuscriptFloor (M.length+37)≤
      fixed M.length (marked G f W).card (ends M) t+fee M W+G.edgeCountIn W.toList) : False := by
  classical
  let H := marked G f W
  let L := W\H
  let j := ends M
  let eH := G.edgeCountIn H.toList
  let eL := G.edgeCountIn L.toList
  let cut := directed G H L
  let e := G.edgeCountIn W.toList
  let cost := fee M W
  change 3≤H.card at enough
  change H.card≤6 at few
  have hW : H⊆W := Finset.filter_subset _ _
  have fit := Finset.card_le_card hW
  have lSize : L.card=30-H.card := by
    rw [←width]
    exact Finset.card_sdiff_of_subset hW
  have lFit : L.card≤31 := by omega
  have dis : Disjoint H L := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have cover : H∪L=W := Finset.union_sdiff_of_subset hW
  have split := (closingThirtySplit%) G H L dis
  rw [cover] at split
  change e=eH+eL+cut at split
  have cross : cut≤H.card*L.card := by
    unfold cut
    rw [directed_rows]
    exact (Finset.sum_le_sum (s:=H) (fun x (_ : x∈H)=>Finset.card_le_card
      (Finset.filter_subset (fun y=>G.adj x y=true) L))).trans_eq (by simp)
  have wCap : e≤211 := capW
  have complete : eH≤(RamseyC9.edgePairs H.card).length := C13CliqueNineShortBudget.edges_cap G H
  have light : eL≤cap L.card := C13CliqueSixRemainder.paid G L lFit avoid
  have rows : cost≤rowLimit W.card j := C13CliqueSixOffContacts.paid M long W out off
  have ⟨general,richness⟩ := C13SixRichDebit.paid M long W out off
  change eH≤5*H.card/2 at general
  obtain ⟨plain,second,fourth⟩ := C13SixMarkedReturnDebits.paid M long brief W out off t chord
  change cost+markLoss t H.card≤4*W.card+4 at plain
  have rc : ∃ rich : Bool,(rich=true→6≤H.card) ∧
      eH≤(if rich then 5*H.card/2 else 2*H.card) ∧
      cost+(if rich then 18 else 0)≤rowLimit W.card j := by
    rcases richness with saved|⟨six,saved⟩
    · exact ⟨false,by simp,saved,by simpa using rows⟩
    change cost+18≤rowLimit W.card j at saved
    exact ⟨true,fun _=>six,general,saved⟩
  obtain ⟨rich,validRich,richEdge,richRows⟩ := rc
  have cc : ∃ active,(active=0 ∨ (3≤active ∧ active≤L.card)) ∧
      cut≤crossLimit W.card active ∧ cost+3*active≤rowLimit W.card j := by
    rcases C13SixActiveDebit.paid M long (by omega) W out off with shallow|⟨c,clo,chi,_,paidCut,saved⟩
    · exact ⟨0,Or.inl rfl,shallow,by simpa using rows⟩
    refine ⟨c,Or.inr ⟨clo,chi⟩,?_,saved⟩
    change cut≤(if c=0 then C13CliqueSixActiveCut.emptyCap W.card else 2*W.card+c-6)
    rwa [ite_eq_right (by omega : c≠0)]
  obtain ⟨active,activeValid,coreCut,coreRows⟩ := cc
  have tc : ∃ two : Bool,eH≤(if two then 5*H.card/2 else H.card/2) ∧
      cut≤(if two then H.card*L.card else L.card) ∧
      cost+markLoss t H.card+(if two then lengthLoss t 2 else 0)≤4*W.card+4 := by
    rcases second with ⟨eMax,cMax⟩|⟨_,paid⟩
    · exact ⟨false,eMax,cMax,by simpa using plain⟩
    exact ⟨true,general,cross,paid⟩
  obtain ⟨two,twoEdges,twoCut,twoRows⟩ := tc
  have fc : ∃ four : Bool,eH≤(if four then 5*H.card/2 else 3*H.card/2) ∧
      cost+markLoss t H.card+(if four then lengthLoss t 4 else 0)≤4*W.card+4 := by
    rcases fourth with light|⟨_,paid⟩
    · exact ⟨false,light,by simpa using plain⟩
    exact ⟨true,general,paid⟩
  obtain ⟨four,fourEdges,fourRows⟩ := fc
  let big := decide (9<eH)
  have bigCap : eH≤(if big then 5*H.card/2 else 9) := by
    by_cases plenty : 9<eH
    · simpa [big,plenty] using general
    simpa [big,plenty] using (show eH≤9 by omega)
  obtain ⟨D⟩ := recruit G L 6
  let r := D.vertices.card
  have rFit : r≤L.card := Finset.card_le_card D.sub
  obtain ⟨loss,minimum⟩ := outer_bound D lFit avoid
  change eL≤cap r+5*(L.card-r) at loss
  change r=0 ∨ 7≤r at minimum
  let joined := decide (H.card*(L.card-r)<cut)
  have excessCut : cut≤(if joined then H.card*L.card else H.card*(L.card-r)) := by
    by_cases live : H.card*(L.card-r)<cut
    · simpa [joined,live] using cross
    simpa [joined,live] using (show cut≤H.card*(L.card-r) by omega)
  have paidLight : cost+(if joined then lightLoss t else 0)≤4*W.card+4 := by
    by_cases live : H.card*(L.card-r)<cut
    · have paid := absorbLight M long brief W out off t chord D live
      change cost+lightLoss t≤4*W.card+4 at paid
      simpa [joined,live] using paid
    have inactive : joined=false := by simp [joined,live]
    rw [inactive,ite_eq_right (by decide : ¬false=true),Nat.add_zero]
    omega
  have absA : cost+max (3*active) (if rich then 18 else 0)≤rowLimit W.card j := by
    rcases le_total (3*active) (if rich then 18 else 0) with h|h
    · rwa [max_eq_right h]
    rwa [max_eq_left h]
  have absB : cost+markLoss t H.card+max (if two then lengthLoss t 2 else 0)
      (if four then lengthLoss t 4 else 0)≤4*W.card+4 := by
    rcases le_total (if two then lengthLoss t 2 else 0) (if four then lengthLoss t 4 else 0) with h|h
    · rwa [max_eq_right h]
    rwa [max_eq_left h]
  have ePaid : e≤eUpper H.card active r rich two four big joined := by
    have hCap := le_min complete (le_min (le_min richEdge (le_min twoEdges fourEdges)) bigCap)
    have lCap := le_min light loss
    have cCap := le_min (le_min (le_min cross coreCut) twoCut) excessCut
    have eqL : cap L.card=fastCap L.card := fastCap_exact ⟨L.card,by omega⟩
    have eqR : cap r=fastCap r := fastCap_exact ⟨r,by omega⟩
    rw [eqL,eqR,lSize] at lCap
    rw [width,lSize] at cCap
    unfold eUpper
    exact le_min wCap (split.trans_le (Nat.add_le_add (Nat.add_le_add hCap lCap) cCap))
  have rowPaid : cost≤costUpper H.card j active t rich two four joined := by
    rw [width] at richRows coreRows absB paidLight
    change cost≤min (min (rowLimit 30 j-(if rich then 18 else 0))
      (min ((4*30+4)-markLoss t H.card-max (if two then lengthLoss t 2 else 0) (if four then lengthLoss t 4 else 0))
        ((4*30+4)-(if joined then lightLoss t else 0)))) (rowLimit 30 j-3*active)
    omega
  change C13OddRimBudget.manuscriptFloor (M.length+37)≤fixed M.length H.card j t+cost+e at dense
  have billed : C13OddRimBudget.manuscriptFloor (M.length+37)≤fixed M.length H.card j t+
      eUpper H.card active r rich two four big joined+costUpper H.card j active t rich two four joined := by omega
  let p : Fin 2 := ⟨M.length-11,by omega⟩
  let h : Fin 4 := ⟨H.card-3,by omega⟩
  have pEq : 11+p.val=M.length := by change 11+(M.length-11)=M.length;omega
  have hEq : 3+h.val=H.card := by change 3+(H.card-3)=H.card;omega
  have lEq : 27-h.val=L.card := by rw [lSize];change 27-(H.card-3)=30-H.card;omega
  have aFit : active<28 := by rcases activeValid with rfl|⟨_,cap⟩ <;> omega
  have solved := estimates p h ⟨j,Nat.lt_succ_of_le (C13CliqueSixPathContacts.end_count M)⟩ t
    ⟨active,aFit⟩ ⟨r,by omega⟩ (by simpa only [lEq] using activeValid) minimum (by simpa only [lEq] using rFit)
    rich two four big joined (by intro full;have := validRich full;change H.card-3=3;omega)
    (by simpa only [pEq,hEq] using billed)
  change 3+h.val=6 ∧ t=0 ∧ big=true ∧ joined=true at solved
  rw [hEq] at solved
  obtain ⟨six,none,richH,touched⟩ := solved
  have many : 9<eH := of_decide_eq_true richH
  have activeCore : H.card*(L.card-r)<cut := of_decide_eq_true touched
  have discharged := last_family M long brief W out off D activeCore six many
  change cost+6≤4*W.card+4 at discharged
  have limit := lastTable p ⟨j,Nat.lt_succ_of_le (C13CliqueSixPathContacts.end_count M)⟩
  change fixed (11+p.val) 6 j 0+(4*30+4-6)+211<C13OddRimBudget.manuscriptFloor (48+p.val) at limit
  have nEq : 48+p.val=M.length+37 := by omega
  rw [pEq,nEq] at limit
  rw [six,none] at dense
  omega


theorem excludes (G : Graph n)
    (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount) (avoid : ¬G.ContainsCycle 13) (f : Fin 6 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (noSeven : ¬∃ g : Fin 7 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true)
    (M : Shortest G f 6) (brief : M.length≤12) (orders : n=M.length+37)
    (counts :
      let W := (cliqueSet f)ᶜ\pathSet M
      let h := (marked G f W).card
      3≤h ∧ h≤6 ∧ G.edgeCountIn W.toList≤211) : False := by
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
  have attachW := (closingThirtyRowBill%) W (fun x hx=>C13CliqueSixShortBudget.att_cap G f clique noSeven (out x hx))
  change (∑ x∈W,(attachments G f x).card)≤
    (W.filter (fun x=>0<(attachments G f x).card)).card+4*H.card at attachW
  have small := edges_cap G K
  rw [kSize] at small
  have kEdges : G.edgeCountIn K.toList≤15 := small.trans (by decide +kernel)
  have kR : Disjoint K R := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_compl.mp y) x)
  have full := (closingThirtySplit%) G K R kR
  rw [show K∪R=Finset.univ from Finset.union_compl _,symmetric G K R] at full
  have all : G.edgeCountIn (Finset.univ : Finset (Fin n)).toList=G.edgeCount := by
    rw [←Graph.edgeCountIn_finRange]
    exact G.edgeCountIn_perm ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr (by simp))
  have sumR : (∑ x∈R,(attachments G f x).card) =
      (∑ x∈P,(attachments G f x).card)+(∑ x∈W,(attachments G f x).card) := by rw [←cover,Finset.sum_union apart]
  rw [all,clique_cut G f R,sumR] at full
  have external := (closingThirtySplit%) G P W apart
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
  exact impossible M long brief W floorW out off avoid counts.1 counts.2.1 counts.2.2 t chords density

#print axioms excludes
end Erdos556External.C13SixThirtyExcluded
