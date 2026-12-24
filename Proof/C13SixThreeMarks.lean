module
import all C13SixSevenCore
import all C13SixActiveDebit
import all C13TwelveWithoutSeven

/-! Christian Hissibini, private. The last profile with three
marked vertices pays for the light side of the actual exterior. -/
namespace Erdos556External.C13SixThreeMarks

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar
open C13CliqueNineShortBudget C13CliqueSixLongBudget C13CliqueSixOffRows
open C13SixActiveChain C13SixLightCoreReturns C13SixThirtyFastArithmetic C13SixSmallMarks
open C13CliqueSixPathContacts (ends)
open C13PartitionEdgeLedger (directed)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

private theorem budgets : ∀ j : Fin 3,∀ t : Fin 6,
    fixed 11 3 j.val t≤56 ∧ rowLimit 31 j.val≤133 ∧
    fixed 11 3 j.val t+128+208<392+C13SixMarkedReturnDebits.markLoss t 3 ∧
    fixed 11 3 j.val t+97+27+223<392+slotLoss 7 t := by decide +kernel

private theorem sparseCore : ∀ r : Fin 29,8≤r.val→
    3+(if r.val=12 then 60 else fastCap r.val)+6*(28-r.val)+3*(28-r.val)≤211 := by decide +kernel

theorem excludes (M : Shortest G f 6) (long : 11≤M.length) (brief : M.length≤12)
    (W : Finset (Fin n)) (width : W.card=31)
    (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    (avoid : ¬G.ContainsCycle 13)
    (noSeven : ¬∃ g : Fin 7 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true)
    (t : Fin 6)
    (chord : t=0 ∨ ∃ a c : Fin 5,a.val+c.val+1=t.val ∧ C13CliqueSixChordBudget.touch M long a c)
    (capW : G.edgeCountIn W.toList≤223)
    (dense : 392≤fixed 11 (marked G f W).card (ends M) t+
      (∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0)))+G.edgeCountIn W.toList)
    (count : (marked G f W).card=3) : False := by
  classical
  let H := marked G f W
  let L := W\H
  let U := C13SixActiveChain.live G (f:=f) W
  let slotsUsed := ∑ x∈W,(slots M x).card
  let fee := ∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0))
  let e := G.edgeCountIn W.toList
  let eH := G.edgeCountIn H.toList
  let eL := G.edgeCountIn L.toList
  let cut := directed G H L
  let j := ends M
  change 392≤fixed 11 H.card j t+fee+e at dense
  change H.card=3 at count
  have feeExact : fee=slotsUsed+U.card := by
    unfold fee slotsUsed U C13SixActiveChain.live
    simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
  have rows := C13SixFourExcess.paid M long W out off
  change slotsUsed≤3*W.card+4 at rows
  have hW : H⊆W := Finset.filter_subset _ _
  have lSize : L.card=28 := by
    have eq : L.card=W.card-H.card := Finset.card_sdiff_of_subset hW
    omega
  have apart : Disjoint H L := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have cover : H∪L=W := Finset.union_sdiff_of_subset hW
  have split := (liveEdgeSplit%) G H L apart
  rw [cover] at split
  change e=eH+eL+cut at split
  have hEdges : eH≤3 := by
    have cap := C13CliqueNineShortBudget.edges_cap G H
    rw [count] at cap
    exact cap.trans (by decide +kernel)
  have jFit : j<3 := Nat.lt_succ_of_le (C13CliqueSixPathContacts.end_count M)
  obtain ⟨fixedCap,rowsCap,low,high⟩ := budgets ⟨j,jFit⟩ t
  change fixed 11 3 j t≤56 at fixedCap
  change rowLimit 31 j≤133 at rowsCap
  change fixed 11 3 j t+128+208<392+C13SixMarkedReturnDebits.markLoss t 3 at low
  change fixed 11 3 j t+97+27+223<392+slotLoss 7 t at high
  rw [count] at dense
  have edgeCap : e≤223 := capW
  have charged := (C13SixMarkedReturnDebits.paid M long brief W out off t chord).1
  change fee+C13SixMarkedReturnDebits.markLoss t H.card≤4*W.card+4 at charged
  rw [count] at charged
  have denseW : 209≤e := by omega
  have noCrowd : U.card≤27 := by
    by_contra! many
    exact C13SixLiveRims.excludes M long W width out avoid (by change 28≤U.card;omega) denseW
  have needed : 212≤e := by omega
  obtain ⟨D,small⟩ := C13SixSevenCore.recruit G L
  let r := D.vertices.card
  have room : r≤L.card := Finset.card_le_card D.sub
  obtain ⟨eBound,shape⟩ := outer_bound D (by omega) avoid
  change eL≤cap r+6*(L.card-r) at eBound
  change r=0 ∨ 8≤r at shape
  have exact := fastCap_exact ⟨r,by omega⟩
  change cap r=fastCap r at exact
  rw [exact] at eBound
  have join : H.card*(L.card-r)<cut := by
    by_contra! sparse
    rcases shape with zero|large
    · have empty : D.vertices=∅ := Finset.card_eq_zero.mp zero
      have light := small (by omega) empty
      change eL+21≤6*L.card at light
      have shallow := C13SixActiveDebit.paid M long (by omega) W out off
      rcases shallow with noCore|⟨a,loA,hiA,hlo,cutCap,returned⟩
      · change cut≤C13CliqueSixActiveCut.emptyCap W.card at noCore
        rw [width,show C13CliqueSixActiveCut.emptyCap 31=58 by decide] at noCore
        omega
      change cut≤2*W.card+a-6 at cutCap
      change fee+3*a≤rowLimit W.card j at returned
      rw [width] at cutCap returned
      omega
    have estimate := sparseCore ⟨r,by omega⟩ large
    change 3+(if r=12 then 60 else fastCap r)+6*(28-r)+3*(28-r)≤211 at estimate
    have tighter : eL≤(if r=12 then 60 else fastCap r)+6*(L.card-r) := by
      by_cases twelve : r=12
      · rw [ite_eq_left twelve]
        have coreCap := C13TwelveWithoutSeven.paid G D.vertices twelve noSeven
        have flat := D.paid
        change eL≤G.edgeCountIn D.vertices.toList+6*(L.card-r) at flat
        omega
      simpa only [ite_eq_right twelve] using eBound
    rw [count,lSize] at sparse
    rw [lSize] at tighter
    omega
  have loss := slotDebit M long brief W out off t chord (by decide : 3≤7) D join
  change slotsUsed+slotLoss 7 t≤3*W.card+4 at loss
  omega

#print axioms excludes
end Erdos556External.C13SixThreeMarks

