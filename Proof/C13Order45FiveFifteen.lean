module
import all C13Order45MarkedSlotFee
import all C13Order45CutBound
import all C13Order45TuranReturn

/-! Christian Hissibini, private. The three-edge marked returns charge
both the real marked subgraph and the available contacts of its rows. -/
namespace Erdos556External.C13Order45FiveFifteen

open RamseyC12 C12CliqueExteriorPaths C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked light degree)
open C13SmallCliqueMarkedBlocks (clique)
open C13SmallCliqueEarGeometry (slots)
open C13SmallCliqueChordCap (pathSet present)
open C13CliqueNineShortBudget (cliqueSet)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed symmetric)
open C13Order45MarkedSlotFee (count)
open C13Order45ReturnCounts (endpoints)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def shape (c : Nat) : Nat × Nat := (c/8,15-c%8)

private def score (b : Option (Nat × Nat)) (chords m h : Nat) : Nat :=
  let l := 24-m
  let em := min (3*m) (min (SimpleGraph.turanNumber m 5)
    ((m-h)+h*(m-h)+(RamseyC9.edgePairs h).length))
  let cut := min (m*l) (max 63 (60+l))
  61+chords+min 144 (em+cut+SimpleGraph.turanNumber l 5)+
    (4+min 4 (count 7 15 0 b))*(m-h)+
    (4+min (min 4 (count 7 15 0 b)) (count 7 15 3 b))*h+6*l

private theorem straightCheck : ∀ m h : Fin 25, h.val≤m.val → score none 0 m.val h.val<382 := by
  simp only [score,SimpleGraph.turanNumber_eq]
  decide +kernel

private theorem chordCheck (c : Fin 64) (skip : C13Order45MaxChord.skip c.val≤5) :
    ∀ m h : Fin 25, h.val≤m.val →
      score (some (shape c.val)) (min 9 (C13Order45MaxChord.candidates 7 15 c.val).length) m.val h.val<382 := by
  have all : ∀ c : Fin 64, C13Order45MaxChord.skip c.val≤5 →
      ∀ m h : Fin 25, h.val≤m.val →
        score (some (shape c.val)) (min 9 (C13Order45MaxChord.candidates 7 15 c.val).length) m.val h.val<382 := by
    simp only [score,SimpleGraph.turanNumber_eq]
    decide +kernel
  exact all c skip

private theorem case_of_cap {n : Nat} {G : Graph n} (T : Triangular G) (five : T.a=2)
    (length : T.route.length=15) (width : (exterior T).card=24)
    (avoid : ¬G.ContainsCycle 13) (dense : 382≤G.edgeCount)
    (C : Option (C13Order45AnchorProfile.Chord T)) {b : Option (Nat × Nat)} (chord : Nat)
    (identified : C.map (fun c=>(c.a.val,c.b.val))=b)
    (pathCap : G.edgeCountIn (pathSet T).toList≤15+chord)
    (check : ∀ m h : Fin 25, h.val≤m.val → score b chord m.val h.val<382) : False := by
  classical
  let W := exterior T
  let M := marked T
  let L := light T
  let E := endpoints G W M 3
  let K := cliqueSet T.vertices
  let P := pathSet T
  let f (z : Fin n) := (row G K z).card+(row G P z).card
  have wSize : W.card=24 := width
  have mSub : M⊆W := Finset.filter_subset _ _
  have lSub : L⊆W := Finset.sdiff_subset
  have mL : Disjoint M L := Finset.disjoint_left.mpr (fun _ s t=>(Finset.mem_sdiff.mp t).2 s)
  have cover : M∪L=W := Finset.union_sdiff_of_subset mSub
  have sizes := Finset.card_union_of_disjoint mL
  rw [cover,wSize] at sizes
  have eSub : E⊆M := Finset.filter_subset _ _
  have eSize := Finset.card_le_card eSub
  have kP : Disjoint K P := Finset.disjoint_left.mpr (by
    intro z hz hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hp
    exact T.route.route.exterior i ((C13CliqueNineShortBudget.in_clique T.vertices _).mp hz))
  have outer : Disjoint (K∪P) W := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_compl.mp b) a)
  have full : K∪P∪W=Finset.univ := Finset.union_compl _
  have all : G.edgeCountIn (Finset.univ : Finset (Fin n)).toList=G.edgeCount := by
    rw [←Graph.edgeCountIn_finRange]
    exact G.edgeCountIn_perm ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr (by simp))
  have ledger := (liveEdgeSplit%) G (K∪P) W outer
  have small := (liveEdgeSplit%) G K P kP
  rw [full,all,small,symmetric G K P,symmetric G (K∪P) W] at ledger
  have cuts : directed G W (K∪P)=∑ z∈W,f z := by
    have distribute : directed G W (K∪P)=directed G W K+directed G W P := by
      simp only [symmetric G W,directed_rows,Finset.sum_union kP]
    rw [distribute,directed_rows,directed_rows,←Finset.sum_add_distrib]
  have key : K.card=5 := by
    change (Finset.univ.map T.vertices).card=5
    rw [Finset.card_map,Finset.card_univ,Fintype.card_fin,five]
    decide
  have complete := C13CliqueNineShortBudget.edges_cap G K
  rw [key] at complete
  change G.edgeCountIn K.toList≤10 at complete
  have anchors := C13SmallCliqueShortContactCap.paid T avoid
  have anchorCap : C13SmallCliqueShortContactCap.cap T.a T.route.length=36 := by rw [length,five];decide
  rw [anchorCap] at anchors
  change directed G P K≤36 at anchors
  rw [cuts] at ledger
  change G.edgeCountIn P.toList≤15+chord at pathCap
  have cash : G.edgeCount≤61+chord+G.edgeCountIn W.toList+(∑ z∈W,f z) := by omega
  have fEq (z : Fin n) : f z=(attachments G T.vertices z).card+(slots T.route z).card := by
    unfold f P K
    rw [(priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.slotCount),
      (priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.anchorCount)]
  have brief : T.route.length≤22 := by omega
  have slotEq (q : Nat) :
      count (C13SmallCliqueMarkedBlocks.threshold T.a) T.route.length q
        (C.map (fun c=>(c.a.val,c.b.val)))=count 7 15 q b := by
    rw [identified,length,show C13SmallCliqueMarkedBlocks.threshold T.a=7 by rw [five];decide]
  have onMark (z : Fin n) (hz : z∈M) :
      f z≤4+min 4 (count 7 15 0 b) := by
    have a := (priorTuran% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
      G T.vertices T.complete T.maximal
      ((priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) (mSub hz))
    have a' : (attachments G T.vertices z).card≤4 :=
      a.trans_eq (show clique T.a-1=4 by rw [five];decide)
    have s4 := C13SmallCliqueRowBounds.marked_row T brief hz
    have cs := C13Order45MarkedSlotFee.zero T C hz
    rw [fEq]
    exact Nat.add_le_add a' (le_min s4 (cs.trans_eq (slotEq 0)))
  have onEnd (z : Fin n) (hz : z∈E) :
      f z≤4+min (min 4 (count 7 15 0 b)) (count 7 15 3 b) := by
    have mk := eSub hz
    have a := (priorTuran% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
      G T.vertices T.complete T.maximal
      ((priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) (mSub mk))
    have a' : (attachments G T.vertices z).card≤4 :=
      a.trans_eq (show clique T.a-1=4 by rw [five];decide)
    have cs := C13Order45MarkedSlotFee.endpoint T C hz
    have byPath := Nat.add_le_add a' (cs.trans_eq (slotEq 3))
    rw [←fEq] at byPath
    exact (le_min (onMark z mk) byPath).trans_eq (Nat.add_min_add_left _ _ _)
  have onLight (z : Fin n) (hz : z∈L) : f z≤6 := by
    have out := lSub hz
    have one : (attachments G T.vertices z).card≤1 := by
      by_contra! many
      exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨out,many⟩)
    rw [fEq]
    by_cases positive : 0 < (attachments G T.vertices z).card
    · have paid := C13SmallCliqueRowBounds.attached_row T brief out positive
      omega
    have paid := C13SmallCliqueRowBounds.any T brief out
    omega
  let R := M \ E
  have dis : Disjoint E R := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have union : E∪R=M := Finset.union_sdiff_of_subset eSub
  have rSize : R.card=M.card-E.card := Finset.card_sdiff_of_subset eSub
  have sums := Finset.sum_union (f:=f) dis
  rw [union] at sums
  have endFee := Finset.sum_le_sum onEnd
  have tailFee := Finset.sum_le_sum (s:=R) (fun z hz=>onMark z (Finset.sdiff_subset hz))
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at endFee tailFee
  rw [rSize,Nat.mul_comm] at tailFee
  rw [Nat.mul_comm] at endFee
  have lFee := Finset.sum_le_sum onLight
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at lFee
  have fee := Finset.sum_union (f:=f) mL
  rw [cover] at fee
  have noSix := T.maximal
  rw [show clique T.a=5 by rw [five];decide] at noSix
  have turanM := C13Order45TuranReturn.inducedCap (r:=5) G M noSix
  have turanL := C13Order45TuranReturn.inducedCap (r:=5) G L noSix
  have free : C13SmallCliqueMarkedPathBound.Free G M 7 := by
    rintro x y ⟨Q⟩
    exact C13Order45ReturnCounts.noMarkedReturn T avoid (by rw [five];decide) (by decide)
      (head_mem Q) (tail_mem Q) ⟨⟨Q.path,fun i=>mSub (Q.contained i)⟩⟩
  have markEdges := C13SmallCliqueMarkedPathBound.paid G M (by decide : 1≤7) free
  have reachedEdges := C13Order45ReturnCounts.markedBound G W M mSub 3 (by decide)
  change G.edgeCountIn M.toList≤(3-1)*(M.card-E.card)/2+E.card*(M.card-E.card)+
    (RamseyC9.edgePairs E.card).length at reachedEdges
  rw [show (3-1)*(M.card-E.card)/2=M.card-E.card by omega] at reachedEdges
  have cuts := C13Order45CutBound.actual T avoid (by rw [five];change 6≤M.card+L.card;omega)
  change directed G M L≤max ((degree T.a-1)*(M.card+L.card-2*(degree T.a-1))+
    (degree T.a-1)*(degree T.a-1)) ((degree T.a-1)*(M.card+L.card)+L.card-
    (degree T.a-1)*(degree T.a-1+1)) at cuts
  rw [←sizes,five] at cuts
  change directed G M L≤max 63 (72+L.card-12) at cuts
  rw [show 72+L.card-12=60+L.card by omega] at cuts
  have product : directed G M L≤M.card*L.card := by
    rw [directed_rows]
    have each (z : Fin n) (_ : z∈M) : (row G L z).card≤L.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have sum := Finset.sum_le_sum each
    rwa [Finset.sum_const,Nat.nsmul_eq_mul] at sum
  have capW := C13SmallCliqueExteriorCaps.paid G W (by omega) avoid
  rw [wSize] at capW
  change G.edgeCountIn W.toList≤144 at capW
  have fullEdges := (liveEdgeSplit%) G M L mL
  rw [cover] at fullEdges
  have bill' : G.edgeCountIn W.toList≤min 144
    (min (3*M.card) (min (SimpleGraph.turanNumber M.card 5)
      ((M.card-E.card)+E.card*(M.card-E.card)+(RamseyC9.edgePairs E.card).length))+
      min (M.card*L.card) (max 63 (60+L.card))+SimpleGraph.turanNumber L.card 5) := by
    have mTop : G.edgeCountIn M.toList≤3*M.card := by omega
    have mCap := le_min mTop (le_min turanM reachedEdges)
    have cutCap := le_min product cuts
    exact le_min capW (by omega)
  have numerical := check ⟨M.card,by omega⟩ ⟨E.card,by omega⟩ eSize
  change score b chord M.card E.card<382 at numerical
  dsimp [score] at numerical
  rw [show 24-M.card=L.card by omega] at numerical
  omega

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (five : T.a=2)
    (length : T.route.length=15) (width : (exterior T).card=24)
    (avoid : ¬G.ContainsCycle 13) (dense : 382≤G.edgeCount) : False := by
  rcases C13Order45MaxChord.recruit T with empty|hit
  · exact case_of_cap T five length width avoid dense none 0 rfl
      (by simpa only [length,Nat.add_zero] using C13Order45MaxChord.straight T empty) straightCheck
  obtain ⟨P⟩ := hit
  have codeFit : P.code<64 := Finset.mem_range.mp (Finset.mem_filter.mp P.exists_edge).1
  have threshold : C13SmallCliqueMarkedBlocks.threshold T.a=7 := by rw [five];decide
  have bounded := C13Order45MaxChord.small P
  rw [threshold] at bounded
  have narrow : G.edgeCountIn (pathSet T).toList≤
      15+(C13Order45MaxChord.candidates 7 15 P.code).length := by
    have estimate := C13Order45MaxChord.paid P
    have invoice : T.route.length+(C13Order45MaxChord.candidates
        (C13SmallCliqueMarkedBlocks.threshold T.a) T.route.length P.code).toFinset.card=
        15+(C13Order45MaxChord.candidates 7 15 P.code).toFinset.card := by rw [length,threshold]
    exact (estimate.trans_eq invoice).trans (Nat.add_le_add_left (List.toFinset_card_le _) _)
  have broad := C13SmallCliqueTightChords.paid T 4 length.symm
  have price : T.route.length+C13SmallCliqueTightChords.cap T.a 4=15+9 := by
    rw [length,five]
    decide
  have broad := broad.trans_eq price
  have tight : G.edgeCountIn (pathSet T).toList≤
      15+min 9 (C13Order45MaxChord.candidates 7 15 P.code).length := by
    rw [←Nat.add_min_add_left]
    exact le_min broad narrow
  have pairing : (some (C13Order45MaxChord.actual P) : Option (C13Order45AnchorProfile.Chord T)).map
      (fun c=>(c.a.val,c.b.val))=some (shape P.code) := by
    dsimp [shape]
    rw [C13Order45MaxChord.actualLeft P,C13Order45MaxChord.actualRight P,length]
  exact case_of_cap T five length width avoid dense (some (C13Order45MaxChord.actual P)) _ pairing tight
    (chordCheck ⟨P.code,codeFit⟩ bounded)

#print axioms excludes
end Erdos556External.C13Order45FiveFifteen
