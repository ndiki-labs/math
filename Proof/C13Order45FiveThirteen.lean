module
import all C13Order45CrownLight
import all C13Order45CutBound

/-! Christian Hissibini, private. At a thirteen-edge return on a
five-clique, the marked path bound and the cap of four for light rows
give incompatible edge budgets at order 45. -/
namespace Erdos556External.C13Order45FiveThirteen

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked light degree)
open C13SmallCliqueMarkedBlocks (clique)
open C13PartitionEdgeLedger (directed)
open C13Order44CrownEmbedding (ModeOf)
open C13Order44CrownPaid (support)
open C13Order45CrownLight (candidates)
open C13SmallCliqueDenseRows (fixed)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem noFiveLight : (candidates 1 5).isEmpty=true := by decide +kernel

private theorem numbers : ∀ m : Fin 27,
    let l := 26-m.val
    60+min 169 (min (3*m.val) (SimpleGraph.turanNumber m.val 5)+
      min (m.val*l) (max 69 (66+l))+SimpleGraph.turanNumber l 5)+7*m.val+4*l<382 := by
  simp only [SimpleGraph.turanNumber_eq]
  decide +kernel

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (five : T.a=2)
    (length : T.route.length=13) (width : (exterior T).card=26)
    (avoid : ¬G.ContainsCycle 13) (dense : 382≤G.edgeCount) : False := by
  classical
  let M := marked T
  let L := light T
  let W := exterior T
  let view : ModeOf T 1 := ⟨length.symm,by rw [five];decide⟩
  have wSize : W.card=26 := width
  have apart : Disjoint M L := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have cover : M∪L=W := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have sizes := Finset.card_union_of_disjoint apart
  rw [cover,wSize] at sizes
  have ledger := (priorTuran% C13Order44CrownLedger Erdos556External.C13Order44CrownLedger.coreLedger)
    T view 2 length.symm avoid
  rw [show fixed T.a 2=60 by rw [five];decide] at ledger
  change G.edgeCount≤60+G.edgeCountIn W.toList+(∑ z∈W,(support view z).length) at ledger
  have add := Finset.sum_union (f:=fun z=>(support view z).length) apart
  rw [cover] at add
  have high (z : Fin n) (hz : z∈M) : (support view z).length≤7 :=
    C13Order44CrownPaid.row_le view (Finset.mem_filter.mp hz).1 avoid
  have low (z : Fin n) (hz : z∈L) : (support view z).length≤4 :=
    C13Order45CrownLight.cap view hz avoid noFiveLight
  have highSum := Finset.sum_le_sum high
  have lowSum := Finset.sum_le_sum low
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at highSum lowSum
  have edges := (liveEdgeSplit%) G M L apart
  rw [cover] at edges
  have capW := C13SmallCliqueExteriorCaps.paid G W (by omega) avoid
  rw [wSize] at capW
  change G.edgeCountIn W.toList≤169 at capW
  have noSix := T.maximal
  rw [show clique T.a=5 by rw [five];decide] at noSix
  have capL := C13Order45TuranReturn.inducedCap (r:=5) G L noSix
  have capM := C13Order45TuranReturn.inducedCap (r:=5) G M noSix
  have free : C13SmallCliqueMarkedPathBound.Free G M 7 := by
    rintro u v ⟨P⟩
    exact C13Order45ReturnCounts.noMarkedReturn T avoid (by rw [five];decide) (by decide)
      (head_mem P) (tail_mem P) ⟨⟨P.path,fun i=>(Finset.mem_filter.mp (P.contained i)).1⟩⟩
  have paidM := C13SmallCliqueMarkedPathBound.paid G M (by decide : 1≤7) free
  have cut := C13Order45CutBound.actual T avoid (by rw [five];change 6≤M.card+L.card;omega)
  change directed G M L≤max ((degree T.a-1)*(M.card+L.card-2*(degree T.a-1))+
    (degree T.a-1)*(degree T.a-1)) ((degree T.a-1)*(M.card+L.card)+L.card-
    (degree T.a-1)*(degree T.a-1+1)) at cut
  rw [←sizes,five] at cut
  change directed G M L≤max 69 (78+L.card-12) at cut
  rw [show 78+L.card-12=66+L.card by omega] at cut
  have cutProduct : directed G M L≤M.card*L.card := by
    rw [directed_rows]
    have each (z : Fin n) (_ : z∈M) : (row G L z).card≤L.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have sum := Finset.sum_le_sum each
    rwa [Finset.sum_const,Nat.nsmul_eq_mul] at sum
  have capM' : G.edgeCountIn M.toList≤min (3*M.card) (SimpleGraph.turanNumber M.card 5) :=
    le_min (by omega) capM
  have cut' := le_min cutProduct cut
  have exact : G.edgeCountIn W.toList≤min 169
    (min (3*M.card) (SimpleGraph.turanNumber M.card 5)+
      min (M.card*L.card) (max 69 (66+L.card))+SimpleGraph.turanNumber L.card 5) :=
    le_min capW (by omega)
  have bad := numbers ⟨M.card,by omega⟩
  change 60+min 169 (min (3*M.card) (SimpleGraph.turanNumber M.card 5)+
      min (M.card*(26-M.card)) (max 69 (66+(26-M.card)))+SimpleGraph.turanNumber (26-M.card) 5)+
        7*M.card+4*(26-M.card)<382 at bad
  rw [show 26-M.card=L.card by omega] at bad
  omega

#print axioms excludes
end Erdos556External.C13Order45FiveThirteen
