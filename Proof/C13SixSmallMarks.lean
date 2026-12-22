module
import all C13SixLiveBudget
import all C13SixLightCoreReturns

/-! Christian Hissibini, private. Short returns from a light core
exclude one or two multiply attached exterior vertices. -/
namespace Erdos556External.C13SixSmallMarks

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueNineShortBudget C13CliqueSixLongBudget C13CliqueSixLongRows C13CliqueSixOffRows
open C13SixActiveChain C13SixLightCoreReturns C13SixThirtyFastArithmetic C13SixChordRowLimits
open C13CliqueSixPathContacts (ends)
open C13PartitionEdgeLedger (directed)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

def slotLoss (d : Nat) (t : Fin 6) : Nat :=
  max (d*(3-contactCap t.val 2))
    (max ((d-1)*(3-contactCap t.val 3)) ((d-2)*(3-contactCap t.val 4)))

theorem slotDebit (M : Shortest G f 6) (long : 11≤M.length) (brief : M.length≤12)
    (W : Finset (Fin n)) (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    (t : Fin 6) (chord : t=0 ∨ ∃ a c : Fin 5,a.val+c.val+1=t.val ∧ C13CliqueSixChordBudget.touch M long a c)
    {d : Nat} (room : 3≤d) (D : Core G (W\marked G f W) d)
    (joined : (marked G f W).card*((W\marked G f W).card-D.vertices.card)<
      directed G (marked G f W) (W\marked G f W)) :
    (∑ x∈W,(slots M x).card)+slotLoss d t≤3*W.card+4 := by
  classical
  have one (k : Fin 5) (low : 2≤k.val) :
      (∑ x∈W,(slots M x).card)+(d-(k.val-2))*(3-contactCap t.val k.val)≤3*W.card+4 := by
    obtain ⟨A,sub,count,paths⟩ := endpoints M W D joined k low (by have := k.isLt;omega)
    let b := contactCap t.val k.val
    have aW : A⊆W := sub.trans Finset.sdiff_subset
    have bound (x : Fin n) (hx : x∈A) : (slots M x).card≤b := by
      obtain ⟨y,mark,⟨P⟩⟩ := paths x hx
      obtain ⟨bare,actual⟩ := C13SixChordRowLimits.paid M long brief out off k mark P
      rcases chord with rfl|⟨a,c,eq,edge⟩
      · exact bare
      have size : a.val+c.val≤4 := by have := t.isLt;omega
      change (slots M x).card≤contactCap t.val k.val
      exact eq ▸ actual a c size edge
    have general := C13SixFourExcess.paid M long W out off
    by_cases big : 3≤b
    · have eq : 3-b=0 := by omega
      change (∑ x∈W,(slots M x).card)+(d-(k.val-2))*(3-b)≤3*W.card+4
      simpa only [eq,Nat.mul_zero,Nat.add_zero] using general
    let R := W\A
    have apart : Disjoint A R := Finset.disjoint_left.mpr (fun _ ha hr=>(Finset.mem_sdiff.mp hr).2 ha)
    have cover : A∪R=W := Finset.union_sdiff_of_subset aW
    have sizes := Finset.card_union_of_disjoint apart
    rw [cover] at sizes
    have paid := Finset.sum_le_sum (s:=A) bound
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at paid
    have rest := C13SixFourExcess.paid M long R (fun x hx=>out x (Finset.mem_sdiff.mp hx).1)
      (fun x hx=>off x (Finset.mem_sdiff.mp hx).1)
    have add := Nat.mul_le_mul_right (3-b) count
    rw [Nat.mul_comm A.card] at add
    have total : (∑ x∈W,(slots M x).card)=(∑ x∈A,(slots M x).card)+(∑ x∈R,(slots M x).card) := by
      rw [←Finset.sum_union apart,cover]
    have restore : (3-b)*A.card+b*A.card=3*A.card := by
      rw [←Nat.add_mul,show 3-b+b=3 by omega]
    change (∑ x∈W,(slots M x).card)+(d-(k.val-2))*(3-b)≤3*W.card+4
    omega
  have two := one 2 (by decide)
  have three := one 3 (by decide)
  have four := one 4 (by decide)
  change (∑ x∈W,(slots M x).card)+d*(3-contactCap t.val 2)≤3*W.card+4 at two
  change (∑ x∈W,(slots M x).card)+(d-1)*(3-contactCap t.val 3)≤3*W.card+4 at three
  change (∑ x∈W,(slots M x).card)+(d-2)*(3-contactCap t.val 4)≤3*W.card+4 at four
  unfold slotLoss
  omega

private def eNoJoin (h r : Nat) : Nat :=
  (RamseyC9.edgePairs h).length+
    (if h=1 then min 211 (fastCap r+5*(31-h-r)) else fastCap r+5*(31-h-r))+
    h*(31-h-r)

private theorem noJoinSmall : ∀ h : Fin 3,1≤h.val→∀ r : Fin 31,
    r.val≤31-h.val→(r.val=0 ∨ 7≤r.val)→∀ j : Fin 3,∀ t : Fin 6,
    fixed 11 h.val j.val t+128+eNoJoin h.val r.val<392 := by decide +kernel

private theorem smallWithReturn : ∀ h : Fin 3,∀ j : Fin 3,∀ t : Fin 6,
    fixed 11 h.val j.val t+128+208<392 ∧
    fixed 11 h.val j.val t+97+27+223<392+slotLoss 6 t := by decide +kernel

theorem excludes (M : Shortest G f 6) (long : 11≤M.length) (brief : M.length≤12)
    (W : Finset (Fin n)) (width : W.card=31)
    (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    (avoid : ¬G.ContainsCycle 13) (t : Fin 6)
    (chord : t=0 ∨ ∃ a c : Fin 5,a.val+c.val+1=t.val ∧ C13CliqueSixChordBudget.touch M long a c)
    (bounds : C13SixThreeDeletionBudget.ThreeDeletionBounds G W)
    (dense : 392≤fixed 11 (marked G f W).card (ends M) t+
      (∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0)))+G.edgeCountIn W.toList)
    (someMark : 1≤(marked G f W).card)
    (few : (marked G f W).card≤2) : False := by
  classical
  let H := marked G f W
  let L := W\H
  let U := live G (f:=f) W
  let slotsUsed := ∑ x∈W,(slots M x).card
  let e := G.edgeCountIn W.toList
  let j := ends M
  change 392≤fixed 11 H.card j t+
    (∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0)))+e at dense
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at dense
  change 392≤fixed 11 H.card j t+(slotsUsed+U.card)+e at dense
  change 1≤H.card at someMark
  change H.card≤2 at few
  have rows := C13SixFourExcess.paid M long W out off
  change slotsUsed≤3*W.card+4 at rows
  have uFit : U.card≤31 := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq width
  have hW : H⊆W := Finset.filter_subset _ _
  have lSize : L.card=31-H.card := by rw [←width];exact Finset.card_sdiff_of_subset hW
  have apart : Disjoint H L := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have cover : H∪L=W := Finset.union_sdiff_of_subset hW
  have split := (liveEdgeSplit%) G H L apart
  rw [cover] at split
  have hEdges := C13CliqueNineShortBudget.edges_cap G H
  have eCap := bounds.2.2
  change e≤223 at eCap
  have jFit : j<3 := Nat.lt_succ_of_le (C13CliqueSixPathContacts.end_count M)
  obtain ⟨low,high⟩ := smallWithReturn ⟨H.card,by omega⟩ ⟨j,jFit⟩ t
  change fixed 11 H.card j t+128+208<392 at low
  change fixed 11 H.card j t+97+27+223<392+slotLoss 6 t at high
  have denseW : 209≤e := by omega
  have noCrowd : U.card≤27 := by
    by_contra! many
    exact C13SixLiveRims.excludes M long W width out avoid (by change 28≤U.card;omega) denseW
  obtain ⟨D⟩ := recruit G L 6
  let r := D.vertices.card
  have room : r≤L.card := Finset.card_le_card D.sub
  obtain ⟨eL,shape⟩ := outer_bound D (by omega) avoid
  change G.edgeCountIn L.toList≤cap r+5*(L.card-r) at eL
  change r=0 ∨ 7≤r at shape
  have exact := fastCap_exact ⟨r,by omega⟩
  change cap r=fastCap r at exact
  rw [exact] at eL
  have feeL : G.edgeCountIn L.toList≤
      (if H.card=1 then min 211 (fastCap r+5*(L.card-r)) else fastCap r+5*(L.card-r)) := by
    by_cases one : H.card=1
    · have actual : L.card=30 := by omega
      have limit := bounds.1.1.2.1 L (Finset.sdiff_subset : L⊆W) actual
      simp only [ite_eq_left one]
      exact le_min limit eL
    simpa only [ite_eq_right one] using eL
  have join : H.card*(L.card-r)<directed G H L := by
    by_contra! sparse
    have rFits : r≤31-H.card := by rwa [←lSize]
    have estimate := noJoinSmall ⟨H.card,by omega⟩ someMark ⟨r,by omega⟩ rFits shape ⟨j,jFit⟩ t
    change fixed 11 H.card j t+128+eNoJoin H.card r<392 at estimate
    have upper : e≤eNoJoin H.card r := by
      unfold eNoJoin
      rw [←lSize]
      exact split.trans_le (Nat.add_le_add (Nat.add_le_add hEdges feeL) sparse)
    omega
  have loss := slotDebit M long brief W out off t chord (by decide : 3≤6) D join
  change slotsUsed+slotLoss 6 t≤3*W.card+4 at loss
  omega

#print axioms slotDebit
#print axioms excludes
end Erdos556External.C13SixSmallMarks

