module
import all C13Order45CutBound
import all C13Order45MarkedPieces

/-! Christian Hissibini, private. Discharge the order-45 four-clique
profile with eleven return edges and twenty-four marked vertices. -/
namespace Erdos556External.C13Order45FourCliqueEnd

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked light degree)
open C13SmallCliqueMarkedBlocks (clique)
open C13PartitionEdgeLedger (directed)
open C13Order43MotifEmbedding (ModeOf)
open C13Order43MotifPaid (support)
open C13SmallCliqueDenseRows (fixed)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (four : T.a=1)
    (length : T.route.length=11) (marks : (marked T).card=24) (others : (light T).card=5)
    (avoid : ¬G.ContainsCycle 13) (dense : 382≤G.edgeCount) : False := by
  classical
  let M := marked T
  let L := light T
  let W := exterior T
  let view : ModeOf T 2 := ⟨length.symm,by rw [four];decide⟩
  have whole : M∪L=W := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have apart : Disjoint M L :=
    Finset.disjoint_left.mpr (fun _ near far=>(Finset.mem_sdiff.mp far).2 near)
  have wSize : W.card=29 := by
    have both := Finset.card_union_of_disjoint apart
    rw [whole,marks,others] at both
    exact both
  have ledger := (earOld% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.exterior_pay)
    T 0 length.symm avoid view
  rw [show fixed T.a 0=49 by rw [four];decide] at ledger
  have each (z : Fin n) (hz : z∈W) : (support view z).length≤6 :=
    C13Order43MotifPaid.row_le view hz avoid
  have total := Finset.sum_le_sum each
  rw [Finset.sum_const,Nat.nsmul_eq_mul,wSize] at total
  have edges := (liveEdgeSplit%) G M L apart
  rw [whole] at edges
  have noFive := T.maximal
  rw [show clique T.a=4 by rw [four];decide] at noFive
  have lightCap := C13Order45TuranReturn.inducedCap (r:=4) G L noFive
  rw [others,show SimpleGraph.turanNumber 5 4=9 by rw [SimpleGraph.turanNumber_eq];decide] at lightCap
  have room : 2*(degree T.a-1)≤(marked T).card+(light T).card := by
    rw [four,marks,others]
    decide
  have cut := C13Order45CutBound.actual T avoid room
  change directed G M L≤max ((degree T.a-1)*(M.card+L.card-2*(degree T.a-1))+
    (degree T.a-1)*(degree T.a-1)) ((degree T.a-1)*(M.card+L.card)+L.card-
    (degree T.a-1)*(degree T.a-1+1)) at cut
  have maxCut : directed G M L≤80 := by
    rw [show M.card=24 from marks,show L.card=5 from others,four] at cut
    exact cut
  have markDense : 69≤G.edgeCountIn M.toList := by
    change G.edgeCount≤49+G.edgeCountIn W.toList+(∑ z∈W,(support view z).length) at ledger
    omega
  have smallCut := C13Order45MarkedPieces.lastFourClique T four avoid marks others markDense
  have sizes : M.card=24 := marks
  have free : C13SmallCliqueMarkedPathBound.Free G M 8 := by
    intro x y
    rintro ⟨P⟩
    have h := C13Order45ReturnCounts.noMarkedReturn T avoid (q:=8)
      (by rw [four];decide) (by decide) (head_mem P) (tail_mem P)
    exact h ⟨⟨P.path,fun i=>(Finset.mem_filter.mp (P.contained i)).1⟩⟩
  have markedCap := C13SmallCliqueMarkedPathBound.paid G M (by decide : 1≤8) free
  rw [sizes] at markedCap
  change directed G M L≤40 at smallCut
  change G.edgeCount≤49+G.edgeCountIn W.toList+(∑ z∈W,(support view z).length) at ledger
  omega

#print axioms excludes
end Erdos556External.C13Order45FourCliqueEnd
