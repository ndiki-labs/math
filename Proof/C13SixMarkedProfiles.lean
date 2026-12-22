module
import all C13SixActiveCutLabels

/-! Christian Hissibini, private. The dense marked pieces and
the active light rows pay distinct losses in the same return budget. -/
namespace Erdos556External.C13SixMarkedProfiles

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueNineShortBudget C13CliqueSixLongBudget C13CliqueSixOffRows
open C13SixMarkedReturnDebits C13SixThirtyFastArithmetic
open C13CliqueSixPathContacts (ends)
open C13PartitionEdgeLedger (directed)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def surviving (h : Nat) : Prop := h≤10 ∨ (17≤h ∧ h≤21)

instance (h : Nat) : Decidable (surviving h) := by
  unfold surviving
  infer_instance

private def markedEdges (h r : Nat) (two four : Bool) : Nat :=
  min (RamseyC9.edgePairs h).length (min (2*h+3*r)
    (min (if two then 2*h+3*r else h/2) (if four then 2*h+3*r else 3*h/2)))

private def lightEdges (l a : Nat) : Nat :=
  min (if l=12 then 60 else fastCap l) (if a=0 then fastCap l else fastCap (l-3)+l)

private def cutEdges (h l a : Nat) (two : Bool) :=
  min (h*l) (min (C13SixActiveCutLabels.cutCap 31 a) (if two then h*l else l))

private def totalEdges (h r a : Nat) (two four : Bool) : Nat :=
  min 223 (markedEdges h r two four+lightEdges (31-h) a+cutEdges h (31-h) a two)

private def returnDebit (h : Nat) (t : Fin 6) (two four : Bool) : Nat :=
  markLoss t h+max (if two then lengthLoss t 2 else 0) (if four then lengthLoss t 4 else 0)

private def prices (h r a u : Nat) (t : Fin 6) (two four : Bool) : Nat :=
  min (128-returnDebit h t two four) (97+u-(18*r+3*a))

private theorem table : ∀ h : Fin 28,4≤h.val →
    surviving h.val ∨
    ∀ r : Fin 5,6*r.val≤h.val→
    ∀ a : Fin 28,a.val≤31-h.val→(a.val=0 ∨ 3≤a.val)→
    ∀ j : Fin 3,∀ t : Fin 6,∀ two four : Bool,
      fixed 11 h.val j.val t+
        max (min 208 (totalEdges h.val r.val a.val two four)+prices h.val r.val a.val 31 t two four)
          (totalEdges h.val r.val a.val two four+prices h.val r.val a.val 27 t two four)<392 := by
  decide +kernel

theorem restrict {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}
    (M : Shortest G f 6) (long : 11≤M.length) (brief : M.length≤12)
    (W : Finset (Fin n)) (width : W.card=31)
    (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    (avoid : ¬G.ContainsCycle 13)
    (noSeven : ¬∃ g : Fin 7 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true)
    (t : Fin 6)
    (chord : t=0 ∨ ∃ a c : Fin 5,a.val+c.val+1=t.val ∧ C13CliqueSixChordBudget.touch M long a c)
    (capW : G.edgeCountIn W.toList≤223)
    (crowd : 28≤(C13SixActiveChain.live G (f:=f) W).card→G.edgeCountIn W.toList≤208)
    (fourMarks : 4≤(marked G f W).card) (maxMarks : (marked G f W).card≤27)
    (dense : 392≤fixed 11 (marked G f W).card (ends M) t+
      (∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0)))+G.edgeCountIn W.toList) :
    surviving (marked G f W).card := by
  classical
  let H := marked G f W
  let L := W\H
  let U := C13SixActiveChain.live G (f:=f) W
  let j := ends M
  let e := G.edgeCountIn W.toList
  let eH := G.edgeCountIn H.toList
  let eL := G.edgeCountIn L.toList
  let cut := directed G H L
  let fee := ∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0))
  let used := ∑ x∈W,(slots M x).card
  change 4≤H.card at fourMarks
  change H.card≤27 at maxMarks
  change surviving H.card
  rcases table ⟨H.card,by omega⟩ fourMarks with yes|test
  · exact yes
  exfalso
  have sub : H⊆W := Finset.filter_subset _ _
  have lSize : L.card=31-H.card := by rw [←width];exact Finset.card_sdiff_of_subset sub
  have apart : Disjoint H L := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have cover : H∪L=W := Finset.union_sdiff_of_subset sub
  have split := (liveEdgeSplit%) G H L apart
  rw [cover] at split
  change e=eH+eL+cut at split
  change 392≤fixed 11 H.card j t+fee+e at dense
  have feeEq : fee=used+U.card := by
    unfold fee used U C13SixActiveChain.live
    simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
  have uFit : U.card≤31 := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq width
  obtain ⟨D,_⟩ := C13SixMarkedComponents.paid M long W out off
  let r := D.count
  let P := D.rich
  have pSize : P.card=6*r := D.size
  have rFit : 6*r≤H.card := D.size ▸ Finset.card_le_card D.sub
  have pW : P⊆W := D.sub.trans sub
  obtain ⟨X,xL,xShape,cross,zeroX,lightCore⟩ := C13SixActiveCutLabels.paid M long (by omega) W (by omega) avoid out off
  let a := X.card
  have aFit : a≤L.card := Finset.card_le_card xL
  have xW : X⊆W := xL.trans Finset.sdiff_subset
  have dis : Disjoint P X := apart.mono D.sub xL
  let Z := P∪X
  let R := W\Z
  have zW : Z⊆W := Finset.union_subset pW xW
  have zSize : Z.card=6*r+a := (Finset.card_union_of_disjoint dis).trans (congrArg (·+a) pSize)
  have seam : Disjoint Z R := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have total : Z∪R=W := Finset.union_sdiff_of_subset zW
  have fit := Finset.card_union_of_disjoint seam
  rw [total,zSize] at fit
  have quietP (x : Fin n) (hx : x∈P) : (slots M x).card=0 := by
    obtain ⟨S,sP,six,many,xS⟩ := D.witness x hx
    obtain ⟨y,yS,⟨Q⟩⟩ := C13SixTwelveRim.start G S six many xS
    have noSlot := (markedMissing%) M long out off (D.sub hx)
      ⟨y,D.sub (sP yS),⟨⟨Q.path,fun i=>pW (sP (Q.contained i))⟩⟩⟩
    exact congrArg Finset.card noSlot
  have quiet (x : Fin n) (hx : x∈Z) : (slots M x).card=0 :=
    (Finset.mem_union.mp hx).elim (quietP x) (zeroX x)
  have rows := C13SixFourExcess.paid M long R (fun x hx=>out x (Finset.mem_sdiff.mp hx).1)
    (fun x hx=>off x (Finset.mem_sdiff.mp hx).1)
  have pay : used+18*r+3*a≤97 := by
    unfold used
    rw [←total,Finset.sum_union seam,Finset.sum_eq_zero quiet,Nat.zero_add]
    omega
  have eh := D.edges
  change eH≤2*H.card+3*r at eh
  have complete := C13CliqueNineShortBudget.edges_cap G H
  change eH≤(RamseyC9.edgePairs H.card).length at complete
  have lBase := C13CliqueSixRemainder.paid G L (by omega) avoid
  have elEq := fastCap_exact ⟨L.card,by omega⟩
  change cap L.card=fastCap L.card at elEq
  change eL≤cap L.card at lBase
  rw [elEq] at lBase
  change eL≤fastCap L.card at lBase
  have lSmall : eL≤(if L.card=12 then 60 else fastCap L.card) := by
    by_cases twelve : L.card=12
    · simp only [ite_eq_left twelve]
      exact C13TwelveWithoutSeven.paid G L twelve noSeven
    simpa only [ite_eq_right twelve] using lBase
  have lCap : eL≤lightEdges L.card a := by
    unfold lightEdges
    refine le_min lSmall ?_
    by_cases zero : a=0
    · simpa only [ite_eq_left zero] using lBase
    simpa only [ite_eq_right zero] using lightCore (show 0<X.card by change 0<a;omega)
  obtain ⟨plain,second,fourth⟩ := C13SixMarkedReturnDebits.paid M long brief W out off t chord
  change fee+markLoss t H.card≤4*W.card+4 at plain
  rw [width] at plain
  have sCast : ∃ two : Bool, eH≤(if two then 2*H.card+3*r else H.card/2) ∧
      cut≤(if two then H.card*L.card else L.card) ∧
      fee+markLoss t H.card+(if two then lengthLoss t 2 else 0)≤4*W.card+4 := by
    rcases second with ⟨edges,cut⟩|⟨_,saved⟩
    · exact ⟨false,edges,cut,by simpa [width] using plain⟩
    have gen : cut≤H.card*L.card := by
      unfold cut
      rw [C13CliqueTenRowLedger.directed_rows]
      exact (Finset.sum_le_sum (s:=H) (fun x (_ : x∈H)=>Finset.card_le_card
        (Finset.filter_subset (fun y=>G.adj x y=true) L))).trans_eq (by simp)
    exact ⟨true,eh,gen,saved⟩
  have fCast : ∃ four : Bool,eH≤(if four then 2*H.card+3*r else 3*H.card/2) ∧
      fee+markLoss t H.card+(if four then lengthLoss t 4 else 0)≤4*W.card+4 := by
    rcases fourth with edges|⟨_,saved⟩
    · exact ⟨false,edges,by simpa [width] using plain⟩
    exact ⟨true,eh,saved⟩
  obtain ⟨two,tEdges,tCut,tPrice⟩ := sCast
  obtain ⟨four,fEdges,fPrice⟩ := fCast
  have debit : fee+returnDebit H.card t two four≤128 := by
    unfold returnDebit
    rw [width] at tPrice fPrice
    omega
  have cutSize : cut≤H.card*L.card := by
    unfold cut
    rw [C13CliqueTenRowLedger.directed_rows]
    exact (Finset.sum_le_sum (s:=H) (fun x (_ : x∈H)=>Finset.card_le_card
      (Finset.filter_subset (fun y=>G.adj x y=true) L))).trans_eq (by simp)
  have finalCut : cut≤cutEdges H.card L.card a two := by
    change cut≤C13SixActiveCutLabels.cutCap W.card a at cross
    rw [width] at cross
    exact le_min cutSize (le_min cross tCut)
  have finalEdges : e≤totalEdges H.card r a two four := by
    unfold totalEdges
    rw [←lSize]
    exact le_min capW (split.trans_le (Nat.add_le_add
      (Nat.add_le_add (le_min complete (le_min eh (le_min tEdges fEdges))) lCap) finalCut))
  have paid := test ⟨r,by omega⟩ rFit ⟨a,by omega⟩ (show a≤31-H.card by rwa [←lSize])
    (show a=0 ∨ 3≤a from xShape) ⟨j,Nat.lt_succ_of_le (C13CliqueSixPathContacts.end_count M)⟩ t two four
  change fixed 11 H.card j t+
    max (min 208 (totalEdges H.card r a two four)+prices H.card r a 31 t two four)
      (totalEdges H.card r a two four+prices H.card r a 27 t two four)<392 at paid
  by_cases small : e≤208
  · have edge := le_min small finalEdges
    have price : fee≤prices H.card r a 31 t two four := by unfold prices;rw [feeEq] at debit ⊢;omega
    have add := Nat.add_le_add edge price
    have high := le_max_left
      (min 208 (totalEdges H.card r a two four)+prices H.card r a 31 t two four)
      (totalEdges H.card r a two four+prices H.card r a 27 t two four)
    omega
  have fitU : U.card≤27 := by
    by_contra! excess
    exact small (crowd (show 28≤U.card by omega))
  have price : fee≤prices H.card r a 27 t two four := by unfold prices;rw [feeEq] at debit ⊢;omega
  have high := le_max_right
    (min 208 (totalEdges H.card r a two four)+prices H.card r a 31 t two four)
    (totalEdges H.card r a two four+prices H.card r a 27 t two four)
  omega

#print axioms restrict
end Erdos556External.C13SixMarkedProfiles

