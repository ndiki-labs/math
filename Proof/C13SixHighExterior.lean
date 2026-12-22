module
import all C13SixThreeLightRows

/-! Christian Hissibini, private. Close the large marked sets using
the same two light rows in both the cut and the marked edge count. -/
namespace Erdos556External.C13SixHighExterior

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueSixLongBudget C13CliqueSixOffRows C13CliqueTenRowLedger
open C13SixThirtyFastArithmetic C13SixLightPairDebit C13SixThreeLightRows
open C13CliqueSixPathContacts (ends)
open C13PartitionEdgeLedger (directed)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def markedBill (h q : Nat) (rich : Bool) : Nat :=
  let general := if rich then 5*h/2 else 2*h
  if 5≤q then min general (q/2+(h-q)+5*(h-q)/2) else general

private def cutBill (h l q : Nat) : Nat :=
  if l≤1 then h*l else h+surcharge l q

private theorem arithmetic : ∀ h : Fin 32,28≤h.val→∀ q : Fin 32,q.val≤h.val→
    ∀ j : Fin 3,∀ t : Fin 6,∀ rich : Bool,
    let l := 31-h.val
    fixed 11 h.val j.val t+
      min 128 (rowLimit 31 j.val-(if rich then 18 else 0))+
      markedBill h.val q.val rich+(RamseyC9.edgePairs l).length+cutBill h.val l q.val<392 := by
  decide +kernel

theorem excludes {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}
    (M : Shortest G f 6) (long : 11≤M.length) (W : Finset (Fin n)) (size : W.card=31)
    (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    (t : Fin 6)
    (dense : 392≤fixed 11 (marked G f W).card (ends M) t+
      (∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0)))+G.edgeCountIn W.toList)
    (many : 28≤(marked G f W).card) : False := by
  classical
  let H := marked G f W
  let L := W\H
  let j := ends M
  let fee := ∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0))
  let e := G.edgeCountIn W.toList
  let eH := G.edgeCountIn H.toList
  let eL := G.edgeCountIn L.toList
  let cut := directed G H L
  have hW : H⊆W := Finset.filter_subset _ _
  have hFit := Finset.card_le_card hW
  change 28≤H.card at many
  have lSize : L.card=31-H.card := by rw [←size];exact Finset.card_sdiff_of_subset hW
  have apart : Disjoint H L := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have cover : H∪L=W := Finset.union_sdiff_of_subset hW
  have split := (liveEdgeSplit%) G H L apart
  rw [cover] at split
  change e=eH+eL+cut at split
  have lEdges : eL≤(RamseyC9.edgePairs L.card).length := C13CliqueNineShortBudget.edges_cap G L
  have free : C13CliqueSevenBipartiteCore.Free G H L := by
    intro x hx y hy
    rw [cover]
    exact no_six M long out hx hy
  have rows := C13CliqueSixOffContacts.paid M long W out off
  change fee≤rowLimit W.card j at rows
  have slotBound := C13SixFourExcess.paid M long W out off
  have capLive : (W.filter (fun x=>0<(attachments G f x).card)).card≤W.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have sumFee : fee=(∑ x∈W,(slots M x).card)+(W.filter (fun x=>0<(attachments G f x).card)).card := by
    unfold fee
    simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
  have feeCap : fee≤128 := by omega
  obtain ⟨general,richer⟩ := C13SixRichDebit.paid M long W out off
  have branch : ∃ rich : Bool,eH≤(if rich then 5*H.card/2 else 2*H.card) ∧
      fee+(if rich then 18 else 0)≤rowLimit W.card j := by
    rcases richer with h|⟨_,credit⟩
    · exact ⟨false,h,by simpa using rows⟩
    exact ⟨true,general,credit⟩
  obtain ⟨rich,markCap,feePaid⟩ := branch
  have trial (q : Nat) (qBound : q≤H.card)
      (extra : 5≤q→eH≤q/2+(H.card-q)+5*(H.card-q)/2)
      (paidCut : cut≤cutBill H.card L.card q) : False := by
    have close := arithmetic ⟨H.card,by omega⟩ many ⟨q,by omega⟩ qBound
      ⟨j,Nat.lt_succ_of_le (C13CliqueSixPathContacts.end_count M)⟩ t rich
    change fixed 11 H.card j t+min 128 (rowLimit 31 j-(if rich then 18 else 0))+
      markedBill H.card q rich+(RamseyC9.edgePairs (31-H.card)).length+cutBill H.card (31-H.card) q<392 at close
    rw [←lSize] at close
    have billed : eH≤markedBill H.card q rich := by
      unfold markedBill
      by_cases enough : 5≤q
      · exact (le_min markCap (extra enough)).trans_eq (by simp [enough])
      simpa only [ite_eq_right enough] using markCap
    rw [size] at feePaid
    change 392≤fixed 11 H.card j t+fee+e at dense
    omega
  by_cases scant : L.card≤1
  · have cutCap : cut≤H.card*L.card := by
      unfold cut
      rw [directed_rows]
      exact (Finset.sum_le_sum (s:=H) (fun x (_ : x∈H)=>Finset.card_le_card
        (Finset.filter_subset (fun y=>G.adj x y=true) L))).trans_eq (by simp)
    exact trial 0 (Nat.zero_le _) (fun h=>False.elim (by omega)) (by simpa [cutBill,scant] using cutCap)
  obtain ⟨u,hu,v,hv,ne,cutCap⟩ := C13SixThreeLightRows.paid apart free (by omega) (by omega)
  let q := (common G H u v).card
  have fit : q≤H.card := Finset.card_le_card ((Finset.inter_subset_left :
    common G H u v⊆row G H u).trans (Finset.filter_subset _ _))
  exact trial q fit (fun enough=>C13SixLightPairDebit.marked_paid apart free hu hv ne enough)
    (by simpa only [cutBill,ite_eq_right scant] using cutCap)

#print axioms excludes
end Erdos556External.C13SixHighExterior

