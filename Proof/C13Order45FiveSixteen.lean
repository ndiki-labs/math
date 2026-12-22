module
import all C13Order45TuranReturn
import all C13Order45CutBound

/-! Christian Hissibini, private. The actual marked/light cut and
the bounds for the two induced shores close the sixteen-edge return. -/
namespace Erdos556External.C13Order45FiveSixteen

open RamseyC12 C12CliqueExteriorPaths C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked light degree)
open C13SmallCliqueMarkedBlocks (clique)
open C13SmallCliqueEarGeometry (slots)
open C13SmallCliqueChordCap (pathSet)
open C13CliqueNineShortBudget (cliqueSet)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed)
open C13SmallCliqueDenseRows (fixed)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

private theorem numbers : ∀ m : Fin 24,
    let l := 23-m.val
    75+min 132 (min (3*m.val) (SimpleGraph.turanNumber m.val 5)+
      min (m.val*l) (max 60 (57+l))+SimpleGraph.turanNumber l 5)+8*m.val+6*l<382 := by
  simp only [SimpleGraph.turanNumber_eq]
  decide +kernel

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (five : T.a=2)
    (length : T.route.length=16) (width : (exterior T).card=23)
    (avoid : ¬G.ContainsCycle 13) (dense : 382≤G.edgeCount) : False := by
  classical
  let M := marked T
  let L := light T
  let W := exterior T
  let K := cliqueSet T.vertices
  let P := pathSet T
  let f (z : Fin n) := (row G K z).card+(row G P z).card
  have wSize : W.card=23 := width
  have apart : Disjoint M L := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have cover : M∪L=W := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have sizes := Finset.card_union_of_disjoint apart
  rw [cover,wSize] at sizes
  have ledger := (priorTuran% C13SmallCliqueDenseRows Erdos556External.C13SmallCliqueDenseRows.baseCount)
    T 5 length.symm avoid
  change G.edgeCount≤fixed T.a 5+G.edgeCountIn W.toList+(directed G W K+directed G W P) at ledger
  have eq : directed G W K+directed G W P=∑ z∈W,f z := by
    rw [directed_rows,directed_rows,←Finset.sum_add_distrib]
  rw [show fixed T.a 5=75 by rw [five];decide,eq] at ledger
  have add := Finset.sum_union (f:=f) apart
  rw [cover] at add
  have brief : T.route.length≤22 := by omega
  have anchors (z : Fin n) (hz : z∈W) : (row G K z).card≤4 := by
    rw [(priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.anchorCount)]
    have bound := (priorTuran% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
      G T.vertices T.complete T.maximal
      ((priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) hz)
    exact bound.trans_eq (show clique T.a-1=4 by rw [five];decide)
  have high (z : Fin n) (hz : z∈M) : f z≤8 := by
    have a := anchors z (Finset.mem_filter.mp hz).1
    have paid := C13SmallCliqueRowBounds.marked_row T brief hz
    unfold f P
    rw [(priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.slotCount)]
    omega
  have low (z : Fin n) (hz : z∈L) : f z≤6 := by
    have out : z∈W := Finset.sdiff_subset hz
    have one : (attachments G T.vertices z).card≤1 := by
      by_contra! many
      exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨out,many⟩)
    unfold f P K
    rw [(priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.slotCount),
      (priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.anchorCount)]
    by_cases positive : 0 < (attachments G T.vertices z).card
    · have paid := C13SmallCliqueRowBounds.attached_row T brief out positive
      omega
    have paid := C13SmallCliqueRowBounds.any T brief out
    omega
  have highSum := Finset.sum_le_sum high
  have lowSum := Finset.sum_le_sum low
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at highSum lowSum
  have edges := (liveEdgeSplit%) G M L apart
  rw [cover] at edges
  have capW := C13SmallCliqueExteriorCaps.paid G W (by omega) avoid
  rw [wSize] at capW
  change G.edgeCountIn W.toList≤132 at capW
  have noSix := T.maximal
  rw [show clique T.a=5 by rw [five];decide] at noSix
  have capL := C13Order45TuranReturn.inducedCap (r:=5) G L noSix
  have capM := C13Order45TuranReturn.inducedCap (r:=5) G M noSix
  have free : C13SmallCliqueMarkedPathBound.Free G M 7 := by
    rintro u v ⟨Q⟩
    exact C13Order45ReturnCounts.noMarkedReturn T avoid (by rw [five];decide) (by decide)
      (head_mem Q) (tail_mem Q) ⟨⟨Q.path,fun i=>(Finset.mem_filter.mp (Q.contained i)).1⟩⟩
  have paidM := C13SmallCliqueMarkedPathBound.paid G M (by decide : 1≤7) free
  have cut := C13Order45CutBound.actual T avoid (by rw [five];change 6≤M.card+L.card;omega)
  change directed G M L≤max ((degree T.a-1)*(M.card+L.card-2*(degree T.a-1))+
    (degree T.a-1)*(degree T.a-1)) ((degree T.a-1)*(M.card+L.card)+L.card-
    (degree T.a-1)*(degree T.a-1+1)) at cut
  rw [←sizes,five] at cut
  change directed G M L≤max 60 (69+L.card-12) at cut
  rw [show 69+L.card-12=57+L.card by omega] at cut
  have cutProduct : directed G M L≤M.card*L.card := by
    rw [directed_rows]
    have each (z : Fin n) (_ : z∈M) : (row G L z).card≤L.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have sum := Finset.sum_le_sum each
    rwa [Finset.sum_const,Nat.nsmul_eq_mul] at sum
  have capM' : G.edgeCountIn M.toList≤min (3*M.card) (SimpleGraph.turanNumber M.card 5) :=
    le_min (by omega) capM
  have cut' := le_min cutProduct cut
  have exact : G.edgeCountIn W.toList≤min 132
    (min (3*M.card) (SimpleGraph.turanNumber M.card 5)+
      min (M.card*L.card) (max 60 (57+L.card))+SimpleGraph.turanNumber L.card 5) :=
    le_min capW (by omega)
  have bad := numbers ⟨M.card,by omega⟩
  change 75+min 132 (min (3*M.card) (SimpleGraph.turanNumber M.card 5)+
      min (M.card*(23-M.card)) (max 60 (57+(23-M.card)))+SimpleGraph.turanNumber (23-M.card) 5)+
        8*M.card+6*(23-M.card)<382 at bad
  rw [show 23-M.card=L.card by omega] at bad
  omega

#print axioms excludes
end Erdos556External.C13Order45FiveSixteen
