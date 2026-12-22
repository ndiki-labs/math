module
import all C13ShortReturnAnchorBudget
import all C13Order45CutBound
import all C13Order45TuranReturn

/-! Use the actual anchor positions of a shortest long ear before
paying the exterior edges. This avoids a separate chord classification
when the straight-ear anchor bound already suffices. -/
namespace Erdos556External.C13TightAnchorReturn

open RamseyC12 C12CliqueExteriorPaths C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliqueMarkedBlocks (clique threshold)
open C13SmallCliquePhysicalCut (exterior marked light degree)
open C13SmallCliqueEarGeometry (slots)
open C13SmallCliqueChordCap (pathSet)
open C13CliqueNineShortBudget (cliqueSet)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed symmetric)
open C13SmallCliqueExteriorCaps (cap)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

def cut (a : Fin 3) (w m : Nat) : Nat :=
  let d := degree a-1
  let l := w-m
  min (m*l) (max (d*(w-2*d)+d*d) (d*w+l-d*(d+1)))

def outerEdges (a : Fin 3) (w m lightCap wholeCap : Nat) : Nat :=
  min wholeCap (min (cap m) ((threshold a-1)*m/2)+lightCap+cut a w m)

def scoreWith (a : Fin 3) (q : Fin 12) (w m lightCap wholeCap lightFee : Nat) : Nat :=
  let p := q.val+11
  (RamseyC9.edgePairs (clique a)).length+p+C13SmallCliqueTightChords.cap a q+
    C13ShortReturnAnchorBudget.charge (clique a) (threshold a) p none+
    outerEdges a w m lightCap wholeCap+(clique a+3)*m+lightFee

def score (a : Fin 3) (q : Fin 12) (w m : Nat) : Nat :=
  scoreWith a q w m (cap (w-m)) (cap w) (6*(w-m))

theorem paidWith {n : Nat} {G : Graph n} (T : Triangular G) (q : Fin 12)
    (length : q.val+11=T.route.length) (width : (exterior T).card≤34)
    (room : 2*(degree T.a-1)≤(exterior T).card) (avoid : ¬G.ContainsCycle 13)
    {lightCap wholeCap lightFee : Nat}
    (lightEdges : G.edgeCountIn (light T).toList≤lightCap)
    (wholeEdges : G.edgeCountIn (exterior T).toList≤wholeCap)
    (lightBill : (∑ z∈light T,((attachments G T.vertices z).card+(slots T.route z).card))≤lightFee) :
    G.edgeCount≤scoreWith T.a q (exterior T).card (marked T).card lightCap wholeCap lightFee := by
  classical
  let W := exterior T
  let M := marked T
  let L := light T
  let K := cliqueSet T.vertices
  let P := pathSet T
  let bill (z : Fin n) := (attachments G T.vertices z).card+(slots T.route z).card
  have mSub : M⊆W := Finset.filter_subset _ _
  have lSub : L⊆W := Finset.sdiff_subset
  have cover : M∪L=W := Finset.union_sdiff_of_subset mSub
  have apart : Disjoint M L := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have sizes := Finset.card_union_of_disjoint apart
  rw [cover] at sizes
  change W.card=M.card+L.card at sizes
  change 2*(degree T.a-1)≤W.card at room
  have lSize : W.card-M.card=L.card := by omega
  have brief : T.route.length≤22 := by omega
  have markFit := Finset.card_le_card mSub
  have limits : ∀ a : Fin 3, 1≤threshold a ∧ threshold a≤10 := by decide
  obtain ⟨pos,short⟩ := limits T.a
  have free : C13SmallCliqueMarkedPathBound.Free G M (threshold T.a) := by
    rintro x y ⟨Q⟩
    exact C13Order45ReturnCounts.noMarkedReturn T avoid le_rfl short
      (head_mem Q) (tail_mem Q) ⟨⟨Q.path,fun i=>mSub (Q.contained i)⟩⟩
  have pathBudget := C13SmallCliqueMarkedPathBound.paid G M pos free
  have em := le_min (C13SmallCliqueExteriorCaps.paid G M (markFit.trans width) avoid)
    (show G.edgeCountIn M.toList≤(threshold T.a-1)*M.card/2 by omega)
  have rectangular : directed G M L≤M.card*L.card := by
    rw [directed_rows]
    have rows (z : Fin n) (_ : z∈M) : (row G L z).card≤L.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have counted := Finset.sum_le_sum rows
    rwa [Finset.sum_const,Nat.nsmul_eq_mul] at counted
  have cutRoom : 2*(degree T.a-1)≤(marked T).card+(light T).card := by
    change 2*(degree T.a-1)≤M.card+L.card
    rw [←sizes]
    exact room
  have prescribed := C13Order45CutBound.actual T avoid cutRoom
  change directed G M L≤max ((degree T.a-1)*(M.card+L.card-2*(degree T.a-1))+
    (degree T.a-1)*(degree T.a-1)) ((degree T.a-1)*(M.card+L.card)+L.card-
      (degree T.a-1)*(degree T.a-1+1)) at prescribed
  rw [←sizes,←lSize] at prescribed
  have mixed : directed G M L≤cut T.a W.card M.card := by
    unfold cut
    rw [lSize]
    rw [lSize] at prescribed
    exact le_min rectangular prescribed
  have outsideEdges := (liveEdgeSplit%) G M L apart
  change G.edgeCountIn (M∪L).toList=
    G.edgeCountIn M.toList+G.edgeCountIn L.toList+directed G M L at outsideEdges
  rw [cover] at outsideEdges
  have outsideCap : G.edgeCountIn W.toList≤outerEdges T.a W.card M.card lightCap wholeCap := by
    unfold outerEdges
    exact le_min wholeEdges
      (outsideEdges.le.trans (Nat.add_le_add (Nat.add_le_add em lightEdges) mixed))
  have markedFee (z : Fin n) (hz : z∈M) : bill z≤clique T.a+3 := by
    have anchor := (priorTuran% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
      G T.vertices T.complete T.maximal
      ((priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) (mSub hz))
    have path := C13SmallCliqueRowBounds.marked_row T brief hz
    have positive : 1≤clique T.a := by unfold clique;omega
    dsimp only [bill]
    omega
  have ms := Finset.sum_le_sum markedFee
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm M.card] at ms
  change (∑ z∈L,bill z)≤lightFee at lightBill
  have fee := Finset.sum_union (f:=bill) apart
  rw [cover] at fee
  have disjoint : Disjoint K P := Finset.disjoint_left.mpr (by
    intro z hz hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hp
    exact T.route.route.exterior i ((C13CliqueNineShortBudget.in_clique T.vertices _).mp hz))
  have complementary : Disjoint (K∪P) W := Finset.disjoint_left.mpr
    (fun _ a b=>(Finset.mem_compl.mp b) a)
  have all : K∪P∪W=Finset.univ := Finset.union_compl _
  have edgesUniv : G.edgeCountIn (Finset.univ : Finset (Fin n)).toList=G.edgeCount := by
    rw [←Graph.edgeCountIn_finRange]
    exact G.edgeCountIn_perm ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
      (List.nodup_finRange _)).mpr (by simp))
  have ledger := (liveEdgeSplit%) G (K∪P) W complementary
  have core := (liveEdgeSplit%) G K P disjoint
  rw [all,edgesUniv,core,symmetric G K P,symmetric G (K∪P) W] at ledger
  have shares : directed G W (K∪P)=∑ z∈W,bill z := by
    have add : directed G W (K∪P)=directed G W K+directed G W P := by
      simp only [symmetric G W,directed_rows,Finset.sum_union disjoint]
    rw [add,directed_rows,directed_rows,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    exact congrArg₂ Nat.add
      ((priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.anchorCount) T z)
      ((priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.slotCount) T z)
  rw [shares] at ledger
  have complete := C13CliqueNineShortBudget.edges_cap G K
  have kSize : K.card=clique T.a := by simp [K,cliqueSet]
  rw [kSize] at complete
  have ch := C13SmallCliqueTightChords.paid T q length
  have an := C13ShortReturnAnchorBudget.paid T none
  change G.edgeCountIn P.toList≤T.route.length+C13SmallCliqueTightChords.cap T.a q at ch
  change directed G P K≤C13ShortReturnAnchorBudget.charge (clique T.a) (threshold T.a) T.route.length none at an
  change G.edgeCount=G.edgeCountIn K.toList+G.edgeCountIn P.toList+directed G P K+
    G.edgeCountIn W.toList+(∑ z∈W,bill z) at ledger
  unfold scoreWith
  rw [length]
  change G.edgeCount≤(RamseyC9.edgePairs (clique T.a)).length+T.route.length+
    C13SmallCliqueTightChords.cap T.a q+
    C13ShortReturnAnchorBudget.charge (clique T.a) (threshold T.a) T.route.length none+
    outerEdges T.a W.card M.card lightCap wholeCap+(clique T.a+3)*M.card+lightFee
  clear * - ledger complete ch an outsideCap ms lightBill fee
  omega

theorem paid {n : Nat} {G : Graph n} (T : Triangular G) (q : Fin 12)
    (length : q.val+11=T.route.length) (width : (exterior T).card≤34)
    (room : 2*(degree T.a-1)≤(exterior T).card) (avoid : ¬G.ContainsCycle 13) :
    G.edgeCount≤score T.a q (exterior T).card (marked T).card := by
  let L := light T
  have lSub : L⊆exterior T := Finset.sdiff_subset
  have lSize : L.card=(exterior T).card-(marked T).card :=
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  have lightFee (z : Fin n) (hz : z∈L) :
      (attachments G T.vertices z).card+(slots T.route z).card≤6 := by
    have brief : T.route.length≤22 := by omega
    have one : (attachments G T.vertices z).card≤1 := by
      by_contra! many
      exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨lSub hz,many⟩)
    by_cases pos : 0<(attachments G T.vertices z).card
    · have path := C13SmallCliqueRowBounds.attached_row T brief (lSub hz) pos
      omega
    have path := C13SmallCliqueRowBounds.any T brief (lSub hz)
    omega
  have sum := Finset.sum_le_sum lightFee
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm L.card] at sum
  have bound := paidWith T q length width room avoid
    (C13SmallCliqueExteriorCaps.paid G L ((Finset.card_le_card lSub).trans width) avoid)
    (C13SmallCliqueExteriorCaps.paid G (exterior T) width avoid) sum
  rwa [lSize] at bound

#print axioms paid
end Erdos556External.C13TightAnchorReturn
