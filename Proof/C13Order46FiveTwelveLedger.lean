module
import all C13Order46AnchorsByEnds
import all C13Order45TuranReturn

/-! Christian Hissibini, private. The two prescribed ends of a twelve-edge
return to a five-clique fix the anchor on each of ten intermediate positions
whenever that position has any contact at all. -/
namespace Erdos556External.C13Order46FiveTwelveLedger

open RamseyC12 C12CliqueExteriorPaths C13CliqueTenRowLedger
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13SmallCliqueMarkedBlocks (clique threshold)
open C13SmallCliqueChordCap (pathSet)
open C13CliqueNineShortBudget (cliqueSet)
open C13Order45AnchorProfile (Position vertex active sameAnchor)
open C13PartitionEdgeLedger (directed symmetric)
open C13Order43MotifEmbedding (ModeOf)
open C13Order43MotifPaid (support contactCount)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

theorem paid {n : Nat} {G : Graph n} (T : Triangular G) (five : T.a=2)
    (length : T.route.length=12) (v : ModeOf T 4) :
    G.edgeCount≤53+G.edgeCountIn (exterior T).toList+
       (∑ z∈exterior T,(support v z).length) := by
  classical
  let W := exterior T
  let K := cliqueSet T.vertices
  let L := pathSet T
  have apart : Disjoint K L := Finset.disjoint_left.mpr (by
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
    exact T.route.route.exterior i ((C13CliqueNineShortBudget.in_clique T.vertices _).mp hx))
  have whole : K∪L∪W=Finset.univ := Finset.union_compl _
  have separate : Disjoint (K∪L) W := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_compl.mp b) a)
  have count : G.edgeCountIn (Finset.univ : Finset (Fin n)).toList=G.edgeCount := by
    rw [←Graph.edgeCountIn_finRange]
    exact G.edgeCountIn_perm ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr (by simp))
  have split := (liveEdgeSplit%) G (K∪L) W separate
  have inner := (liveEdgeSplit%) G K L apart
  have across : directed G W (K∪L)=∑ z∈W,(support v z).length := by
    rw [directed_rows]
    exact Finset.sum_congr rfl (fun z _=>(contactCount v z).symm)
  rw [whole,count,inner,symmetric G K L,symmetric G (K∪L) W,across] at split
  have capCore := C13Order46AnchorsByEnds.thirteen T five length
  change directed G L K≤22 at capCore
  have chords := C13SmallCliqueTightChords.paid T 1 length.symm
  have chordRoom : C13SmallCliqueTightChords.cap T.a 1=9 := by rw [five];decide
  rw [chordRoom,length] at chords
  change G.edgeCountIn L.toList≤12+9 at chords
  have kSize : K.card=5 := by
    change (Finset.univ.map T.vertices).card=5
    rw [Finset.card_map,Finset.card_univ,Fintype.card_fin,five]
    decide
  have edges := C13CliqueNineShortBudget.edges_cap G K
  rw [kSize] at edges
  change G.edgeCountIn K.toList≤10 at edges
  change G.edgeCount≤53+G.edgeCountIn W.toList+∑ z∈W,(support v z).length
  omega

#print axioms paid
end Erdos556External.C13Order46FiveTwelveLedger
