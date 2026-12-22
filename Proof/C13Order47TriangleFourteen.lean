module
import all C13Order47TriangleFourteenContacts
import all C13Order47TriangleFourteenDense
import all C13Order45CutBound
import all C13ExteriorFourPathBound
import all C13TwoStepEndpointBudget
import all C13SmallCliqueShortContactCap

/-! Christian Hissibini, private. The three-edge marked returns charge
both the real marked subgraph and the available contacts of its rows. -/
namespace Erdos556External.C13Order47TriangleFourteen

open RamseyC12 C12CliqueExteriorPaths C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked light degree)
open C13SmallCliqueMarkedBlocks (clique threshold)
open C13SmallCliqueEarGeometry (slots)
open C13SmallCliqueChordCap (pathSet present)
open C13CliqueNineShortBudget (cliqueSet)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed symmetric)
open C13Order45MarkedSlotFee (count)
open C13Order45ReturnCounts (endpoints)
open C12ShortCircumference (relation)
open C13Order47TriangleFourteenProfiles
open C13Order47TriangleFourteenContacts (fee)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem case_of_cap {n : Nat} {G : Graph n} (T : Triangular G) (tri : T.a=0)
    (length : T.route.length=14) (width : (exterior T).card=29)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount)
    (capW : G.edgeCountIn (exterior T).toList≤197) (i : Fin 9)
    (chord : Nat) (pathCap : G.edgeCountIn (pathSet T).toList≤14+chord)
    (basic : 17+chord+directed G (pathSet T) (cliqueSet T.vertices)≤(budget i).fixed)
    (allMark : ∀ z∈marked T,fee T z≤(budget i).anyMark)
    (allEnd : ∀ z∈endpoints G (exterior T) (marked T) (budget i).q,
      fee T z≤(budget i).reached) : False := by
  classical
  let W := exterior T
  let M := marked T
  let L := light T
  let q := (budget i).q
  let E := endpoints G W M q
  let K := cliqueSet T.vertices
  let P := pathSet T
  let f (z : Fin n) := (row G K z).card+(row G P z).card
  have wSize : W.card=29 := width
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
  have key : K.card=clique T.a := by
    change (Finset.univ.map T.vertices).card=clique T.a
    rw [Finset.card_map,Finset.card_univ,Fintype.card_fin]
  have complete := C13CliqueNineShortBudget.edges_cap G K
  rw [key] at complete
  rw [cuts] at ledger
  change G.edgeCountIn P.toList≤14+chord at pathCap
  have ck : clique T.a=3 := by rw [tri];decide
  rw [ck] at complete
  change G.edgeCountIn K.toList≤3 at complete
  change 17+chord+directed G P K≤(budget i).fixed at basic
  have cash : G.edgeCount≤(budget i).fixed+G.edgeCountIn W.toList+(∑ z∈W,f z) := by
    clear * - ledger complete basic pathCap
    omega
  have fEq (z : Fin n) : f z=fee T z := by
    unfold f P K fee
    rw [(priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.slotCount),
      (priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.anchorCount)]
  have onMark (z : Fin n) (hz : z∈M) : f z≤(budget i).anyMark := (fEq z).trans_le (allMark z hz)
  have onEnd (z : Fin n) (hz : z∈E) : f z≤(budget i).reached := (fEq z).trans_le (allEnd z hz)
  have onLight (z : Fin n) (hz : z∈L) : f z≤5 := by
    have out := lSub hz
    have one : (attachments G T.vertices z).card≤1 := by
      by_contra! many
      exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨out,many⟩)
    rw [fEq,fee]
    have lowSlots := C13Order45FourteenSlots.cap T (.inl tri) length out avoid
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
  have turanM := C13Order45TuranReturn.inducedCap (r:=clique T.a) G M T.maximal
  have turanL := C13Order45TuranReturn.inducedCap (r:=clique T.a) G L T.maximal
  have tag : threshold T.a=9 := by rw [tri];decide
  have free : C13SmallCliqueMarkedPathBound.Free G M (threshold T.a) := by
    rintro x y ⟨Q⟩
    exact C13Order45ReturnCounts.noMarkedReturn T avoid le_rfl (by omega)
      (head_mem Q) (tail_mem Q) ⟨⟨Q.path,fun i=>mSub (Q.contained i)⟩⟩
  have markEdges := C13SmallCliqueMarkedPathBound.paid G M (by omega) free
  have qPos : 1≤q := positive i
  have reachedEdges := C13Order45ReturnCounts.markedBound G W M mSub q qPos
  have leaves := C13TwoStepEndpointBudget.paid G W M L mSub lSub
  have reached : G.edgeCountIn M.toList≤(q-1)*(M.card-E.card)/2+
        (if q=2 then E.card else E.card*(M.card-E.card))+(RamseyC9.edgePairs E.card).length := by
    by_cases exactQuery : q=2
    · dsimp only [E]
      rw [exactQuery,ite_eq_left rfl]
      simpa only [show (2:Nat)-1=1 by decide,Nat.one_mul] using leaves.1
    simpa only [ite_eq_right exactQuery] using reachedEdges
  rw [ck] at turanM turanL
  have cuts := C13Order45CutBound.actual T avoid (by rw [←sizes,tri];decide)
  let d := degree T.a-1
  change directed G M L≤max (d*(M.card+L.card-2*d)+d*d) (d*(M.card+L.card)+L.card-d*(d+1)) at cuts
  dsimp only [d] at cuts
  rw [←sizes,tri] at cuts
  change directed G M L≤max 100 (116+L.card-20) at cuts
  rw [show 116+L.card-20=96+L.card by omega] at cuts
  have product : directed G M L≤M.card*L.card := by
    rw [directed_rows]
    have each (z : Fin n) (_ : z∈M) : (row G L z).card≤L.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have sum := Finset.sum_le_sum each
    rwa [Finset.sum_const,Nat.nsmul_eq_mul] at sum
  have fullEdges := (liveEdgeSplit%) G M L mL
  rw [cover] at fullEdges
  rw [tag] at markEdges
  change 2*G.edgeCountIn M.toList≤8*M.card at markEdges
  have mTop : G.edgeCountIn M.toList≤4*M.card := by
    clear * - markEdges
    omega
  have mCap := le_min mTop (le_min turanM reached)
  let ordinary := min (M.card*L.card) (max 100 (96+L.card))
  let cut := if q=2 then min ordinary (max 1 E.card*L.card)
    else if q=4 ∧ E.card=0 then min ordinary (M.card+2*L.card) else ordinary
  have cutCap : directed G M L≤cut := by
    have standard : directed G M L≤ordinary := le_min product cuts
    unfold cut
    by_cases h : q=2
    · rw [ite_eq_left h]
      have eEq : E=endpoints G W M 2 := by dsimp only [E];rw [h]
      exact le_min standard (eEq.symm ▸ leaves.2)
    rw [ite_eq_right h]
    split
    · rename_i info
      have noRemark (x : Fin n) (hx : x∈M) (y : Fin n) (hy : y∈M) :
          ¬Nonempty (On (relation G) 4 x y (↑(M∪L) : Set (Fin n))) := by
        rintro ⟨P⟩
        rw [cover] at P
        have located : x∈E := Finset.mem_filter.mpr ⟨hx,y,hy,⟨info.1.symm ▸ P⟩⟩
        rw [Finset.card_eq_zero.mp info.2] at located
        exact Finset.notMem_empty _ located
      exact le_min standard (C13ExteriorFourPathBound.cuts G M L mL noRemark).2
    exact standard
  have bill : G.edgeCountIn W.toList≤exteriorBound q M.card E.card := by
    unfold exteriorBound
    rw [show 29-M.card=L.card by omega]
    apply le_min capW
    have charge := fullEdges.le.trans (Nat.add_le_add (Nat.add_le_add mCap turanL) cutCap)
    exact charge.trans_eq (by dsimp only [cut,ordinary];ac_rfl)
  have only : E.card≠1 := by
    intro eq
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<E.card by omega)
    obtain ⟨xMark,y,yMark,⟨Q⟩⟩ := Finset.mem_filter.mp hx
    let reverse : On (relation G) q y x (↑W : Set (Fin n)) :=
      ⟨Q.path.reverse,fun j=>Q.contained (Fin.rev j)⟩
    have hy : y∈E := Finset.mem_filter.mpr ⟨yMark,x,xMark,⟨reverse⟩⟩
    have same : x=y := Finset.card_le_one.mp (by omega : E.card≤1) x hx y hy
    have separated : (0 : Fin (q+1))≠Fin.last q := by
      intro eq
      have := congrArg Fin.val eq
      change 0=q at this
      omega
    exact separated (Q.path.injective (Q.path.first.trans (same.trans Q.path.last.symm)))
  let m : Fin 30 := ⟨M.card,by omega⟩
  let u : Fin (m.val+1) := ⟨E.card,by change E.card<M.card+1;omega⟩
  have numerical := strict m i u only
  change score (budget i) M.card E.card<389 at numerical
  dsimp only [score] at numerical
  rw [show 29-M.card=L.card by omega] at numerical
  change G.edgeCountIn W.toList≤exteriorBound (budget i).q M.card E.card at bill
  clear * - dense cash fee sums endFee tailFee lFee bill numerical
  omega

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (tri : T.a=0)
    (length : T.route.length=14) (width : (exterior T).card=29)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount) : False := by
  by_cases high : 198≤G.edgeCountIn (exterior T).toList
  · exact C13Order47TriangleFourteenDense.excludes T tri length width avoid dense high
  have exteriorCap : G.edgeCountIn (exterior T).toList≤197 := by omega
  have tag : threshold T.a=9 := by rw [tri];decide
  rcases C13Order45MaxChord.recruit T with empty|hit
  · have anchors : directed G (pathSet T) (cliqueSet T.vertices)≤anchorBudget 64 := by
      have raw := C13SmallCliqueShortContactCap.paid T avoid
      rw [show C13SmallCliqueShortContactCap.cap T.a T.route.length=18 by rw [length,tri];decide] at raw
      exact raw
    obtain ⟨i,basic,mark,endpoint⟩ := C13Order47TriangleFourteenContacts.actual T tri length avoid
      64 (.inl rfl) none rfl anchors
    have line : G.edgeCountIn (pathSet T).toList≤14+chordBudget 64 := by
      simpa only [length,show chordBudget 64=0 by decide,Nat.add_zero] using
        C13Order45MaxChord.straight T empty
    exact case_of_cap T tri length width avoid dense exteriorCap i _ line basic mark endpoint
  obtain ⟨P⟩ := hit
  have codeFit : P.code<64 := Finset.mem_range.mp (Finset.mem_filter.mp P.exists_edge).1
  have bounded := C13Order45MaxChord.small P
  rw [tag] at bounded
  let c : Fin 65 := ⟨P.code,by omega⟩
  have narrow : G.edgeCountIn (pathSet T).toList≤
      14+(C13Order45MaxChord.candidates 9 14 P.code).length := by
    have estimate := C13Order45MaxChord.paid P
    rw [length,tag] at estimate
    exact estimate.trans (Nat.add_le_add_left (List.toFinset_card_le _) _)
  have broad := C13SmallCliqueTightChords.paid T 3 length.symm
  rw [length,tri] at broad
  have tight : G.edgeCountIn (pathSet T).toList≤14+chordBudget P.code := by
    unfold chordBudget
    rw [ite_eq_right (by omega)]
    split
    · rename_i shape
      exact C13Order47TriangleFourteenChordDebits.paid P tri length shape
    rw [←Nat.add_min_add_left]
    exact le_min broad narrow
  have pairing : (some (C13Order45MaxChord.actual P) : Option (C13Order45AnchorProfile.Chord T)).map
      (fun x=>(x.a.val,x.b.val))=address P.code := by
    unfold address
    rw [ite_eq_right (by omega)]
    dsimp
    rw [C13Order45MaxChord.actualLeft P,C13Order45MaxChord.actualRight P,length]
  obtain ⟨i,basic,mark,endpoint⟩ := C13Order47TriangleFourteenContacts.actual T tri length avoid
    c (.inr bounded) (some (C13Order45MaxChord.actual P)) pairing
    (C13Order46TriangleFourteenAnchors.paid tri length avoid P)
  exact case_of_cap T tri length width avoid dense exteriorCap i _ tight basic mark endpoint

#print axioms excludes
end Erdos556External.C13Order47TriangleFourteen
