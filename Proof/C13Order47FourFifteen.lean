module
import all C13Order47FourFifteenProfiles
import all C13Order47FourFifteenLight
import all C13Order47CleanAtSix
import all C13Order47ShortBudget
import all C13ExteriorFourPathBound

/-! Christian Hissibini, private. Close the fifteen-edge return
to a four-clique at order 47 on the actual exterior and its cuts. -/
namespace Erdos556External.C13Order47FourFifteen

open C13Order47FourFifteenProfiles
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
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem case_of_cap {n : Nat} {G : Graph n} (T : Triangular G) (four : T.a=1)
    (length : T.route.length=15) (width : (exterior T).card=27)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount)
    (C : Option (C13Order45AnchorProfile.Chord T)) {b : Option (Nat × Nat)} (chord : Nat)
    (identified : C.map (fun c=>(c.a.val,c.b.val))=b)
    (pathCap : G.edgeCountIn (pathSet T).toList≤15+chord)
    (contact : Nat) (anchors : directed G (pathSet T) (cliqueSet T.vertices)≤contact)
    (profile : Fits (21+chord+contact) (base b) (reached b)) : False := by
  classical
  let W := exterior T
  let M := marked T
  let L := light T
  let rQ := (4 : Nat)
  let E := endpoints G W M rQ
  let K := cliqueSet T.vertices
  let P := pathSet T
  let f (z : Fin n) := (attachments G T.vertices z).card+(slots T.route z).card
  have wSize : W.card=27 := width
  have mSub : M⊆W := Finset.filter_subset _ _
  have lSub : L⊆W := Finset.sdiff_subset
  have mL : Disjoint M L := Finset.disjoint_left.mpr (fun _ s t=>(Finset.mem_sdiff.mp t).2 s)
  have cover : M∪L=W := Finset.union_sdiff_of_subset mSub
  have sizes := Finset.card_union_of_disjoint mL
  rw [cover,wSize] at sizes
  have eSub : E⊆M := Finset.filter_subset _ _
  have eSize := Finset.card_le_card eSub
  have cash : G.edgeCount≤21+chord+contact+G.edgeCountIn W.toList+(∑ z∈W,f z) := by
    have pathFee : G.edgeCountIn (pathSet T).toList≤T.route.length+chord := by
      rw [length]
      exact pathCap
    have all := C13Order47ShortBudget.ledger T pathFee anchors f (fun _=>rfl)
    rw [length,congrArg clique four] at all
    exact all
  have brief : T.route.length≤22 := by omega
  have slotEq (k : Nat) :
      count (threshold T.a) T.route.length k (C.map (fun c=>(c.a.val,c.b.val)))=count 8 15 k b := by
    rw [identified,length,show threshold T.a=8 by rw [four];decide]
  have anchorFee (z) (hz : z∈W) : (attachments G T.vertices z).card≤clique T.a-1 :=
    (priorTuran% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
      G T.vertices T.complete T.maximal
      ((priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) hz)
  have onMark (z : Fin n) (hz : z∈M) : f z≤base b := by
    have s4 := C13SmallCliqueRowBounds.marked_row T brief hz
    have cs := C13Order45MarkedSlotFee.zero T C hz
    have anchor := (anchorFee z (mSub hz)).trans_eq (show clique T.a-1=3 by rw [four];decide)
    change (attachments G T.vertices z).card+(slots T.route z).card≤_
    exact Nat.add_le_add anchor (le_min s4 (cs.trans_eq (slotEq 0)))
  have onEnd (z : Fin n) (hz : z∈E) : f z≤reached b := by
    have mk := eSub hz
    have cs := C13Order45MarkedSlotFee.endpoint T C hz
    have anchor := (anchorFee z (mSub mk)).trans_eq (show clique T.a-1=3 by rw [four];decide)
    have byPath := Nat.add_le_add anchor (cs.trans_eq (slotEq rQ))
    change f z≤3+count 8 15 4 b at byPath
    exact le_min (onMark z mk) byPath
  have topMark (z : Fin n) (hz : z∈M) : f z≤7 := by
    have one := anchorFee z (mSub hz)
    have two := C13SmallCliqueRowBounds.marked_row T brief hz
    rw [show clique T.a-1=3 by rw [four];decide] at one
    change (attachments G T.vertices z).card+(slots T.route z).card≤7
    omega
  have one (z : Fin n) (hz : z∈L) : (attachments G T.vertices z).card≤1 := by
    by_contra! many
    exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨lSub hz,many⟩)
  have topLight (z : Fin n) (hz : z∈L) : f z≤6 := by
    have one := one z hz
    change (attachments G T.vertices z).card+(slots T.route z).card≤6
    by_cases active : 0<(attachments G T.vertices z).card
    · have slots := C13SmallCliqueRowBounds.attached_row T brief (lSub hz) active
      omega
    have slots := C13SmallCliqueRowBounds.any T brief (lSub hz)
    omega
  by_cases high : 171≤G.edgeCountIn W.toList
  · have noSix :=
      (priorTuran% C13Order46ShortLightProfiles Erdos556External.C13Order46ShortLightProfiles.noSix) T
    obtain ⟨D⟩ := C13Order44DenseCut.recruit27 G W width avoid noSix high
    have pay := C13Order47CleanAtSix.paid D avoid f 7 (by decide) topMark topLight (by
      intro x y hx hy dx dy path
      have xSmall := one x hx
      have ySmall := one y hy
      change 6≤(attachments G T.vertices x).card+(slots T.route x).card at dx
      change 6≤(attachments G T.vertices y).card+(slots T.route y).card at dy
      exact C13Order47FourFifteenLight.noReturn T length four avoid (lSub hx) (lSub hy)
        (by omega) (by omega) path)
    have sizes := Finset.card_union_of_disjoint D.apart
    rw [D.cover,wSize] at sizes
    have table : ∀ i : Fin 28,i.val*(27-i.val)≤182 := by decide +kernel
    have product := table ⟨D.A.card,by omega⟩
    change D.A.card*(27-D.A.card)≤182 at product
    rw [show 27-D.A.card=D.B.card by omega] at product
    have paidEdges := D.product
    change G.edgeCountIn W.toList≤D.A.card*D.B.card at paidEdges
    have defects := C13Order44CleanFee.dirtyCap D
    change (W\C13Order44CleanFee.clean D).card≤2*((D.A.card*D.B.card-G.edgeCountIn W.toList)/2) at defects
    have hFee := C13Order47FourFifteenProfiles.fee_le profile
    change (∑ z∈W,f z)≤5*W.card+2*(W\C13Order44CleanFee.clean D).card+4 at pay
    rw [wSize] at pay
    omega
  have sparse : G.edgeCountIn W.toList≤170 := by omega
  have lFee := Finset.sum_le_sum topLight
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at lFee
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
  have fee := Finset.sum_union (f:=f) mL
  rw [cover] at fee
  have turanM := C13Order45TuranReturn.inducedCap (r:=clique T.a) G M T.maximal
  have turanL := C13Order45TuranReturn.inducedCap (r:=clique T.a) G L T.maximal
  have first : 1≤threshold T.a := by rw [four];decide
  have last : threshold T.a≤10 := by rw [four];decide
  have qPos : 1≤rQ := by decide
  have cutRoom : 2*(degree T.a-1)≤27 := by rw [four];decide
  have free : C13SmallCliqueMarkedPathBound.Free G M (threshold T.a) := by
    rintro x y ⟨Q⟩
    exact C13Order45ReturnCounts.noMarkedReturn T avoid le_rfl last
      (head_mem Q) (tail_mem Q) ⟨⟨Q.path,fun i=>mSub (Q.contained i)⟩⟩
  have markEdges := C13SmallCliqueMarkedPathBound.paid G M first free
  have reachedEdges := C13Order45ReturnCounts.markedBound G W M mSub rQ qPos
  change G.edgeCountIn M.toList≤(rQ-1)*(M.card-E.card)/2+E.card*(M.card-E.card)+
    (RamseyC9.edgePairs E.card).length at reachedEdges
  have cuts := C13Order45CutBound.actual T avoid (by rw [←sizes];exact cutRoom)
  let d := degree T.a-1
  change directed G M L≤max (d*(M.card+L.card-2*d)+d*d) (d*(M.card+L.card)+L.card-d*(d+1)) at cuts
  rw [←sizes] at cuts
  have product : directed G M L≤M.card*L.card := by
    rw [directed_rows]
    have each (z : Fin n) (_ : z∈M) : (row G L z).card≤L.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have sum := Finset.sum_le_sum each
    rwa [Finset.sum_const,Nat.nsmul_eq_mul] at sum
  have fullEdges := (liveEdgeSplit%) G M L mL
  rw [cover] at fullEdges
  have mTop : G.edgeCountIn M.toList≤(threshold T.a-1)*M.card/2 := by omega
  have mCap := le_min mTop (le_min turanM reachedEdges)
  let d := degree T.a-1
  let ordinary := min (M.card*L.card) (max (d*(27-2*d)+d*d) (d*27+L.card-d*(d+1)))
  let cut := if E.card=0 then min ordinary (M.card+2*L.card) else ordinary
  have cutCap : directed G M L≤cut := by
    have old : directed G M L≤ordinary := le_min product cuts
    unfold cut
    split
    · rename_i none
      have noReturn (x : Fin n) (hx : x∈M) (y : Fin n) (hy : y∈M) :
          ¬Nonempty (On (C12ShortCircumference.relation G) 4 x y (↑(M∪L) : Set (Fin n))) := by
        rintro ⟨Q⟩
        rw [cover] at Q
        have location : x∈E := Finset.mem_filter.mpr ⟨hx,y,hy,⟨Q⟩⟩
        rw [Finset.card_eq_zero.mp none] at location
        exact Finset.notMem_empty _ location
      exact le_min old (C13ExteriorFourPathBound.cuts G M L mL noReturn).2
    exact old
  have top := le_min sparse (fullEdges.le.trans (Nat.add_le_add (Nat.add_le_add mCap turanL) cutCap))
  have refCount : (RamseyC9.edgePairs E.card).length=E.card*(E.card-1)/2 := by
    have eq : ∀ e : Fin 35,(RamseyC9.edgePairs e.val).length=e.val*(e.val-1)/2 := by decide +kernel
    exact eq ⟨E.card,by omega⟩
  have edgeBound : G.edgeCountIn W.toList≤edgeCap M.card E.card := by
    have ck : clique T.a=4 := by rw [four];decide
    have th : threshold T.a=8 := by rw [four];decide
    have dg : degree T.a-1=3 := by rw [four];decide
    dsimp only [cut,ordinary,d,rQ] at top
    rw [th,ck,refCount,dg,show 3*(27-2*3)+3*3=72 by decide,
      show 3*27+L.card-3*(3+1)=69+L.card by omega] at top
    simp only [edgeCap,show 27-M.card=L.card by omega]
    exact top
  have noOne : E.card≠1 := by
    intro eq
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<E.card by omega)
    obtain ⟨xMark,y,yMark,⟨P⟩⟩ := Finset.mem_filter.mp hx
    let reverse : On (C12ShortCircumference.relation G) rQ y x (↑W : Set (Fin n)) :=
      ⟨P.path.reverse,fun i=>P.contained (Fin.rev i)⟩
    have hy : y∈E := Finset.mem_filter.mpr ⟨yMark,x,xMark,⟨reverse⟩⟩
    have same : x=y := Finset.card_le_one.mp (by omega : E.card≤1) x hx y hy
    have separated : (0 : Fin (rQ+1))≠Fin.last rQ := by decide
    have ends : P.path.vertex 0=P.path.vertex (Fin.last rQ) := P.path.first.trans (same.trans P.path.last.symm)
    exact separated (P.path.injective ends)
  have strict := C13Order47FourFifteenProfiles.strict profile M.card E.card (by omega) eSize noOne
  rw [score,show 27-M.card=L.card by omega] at strict
  clear * - cash fee sums endFee tailFee lFee edgeBound strict dense
  omega

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (four : T.a=1)
    (length : T.route.length=15) (width : (exterior T).card=27)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount) : False := by
  rcases C13Order45MaxChord.recruit T with empty|hit
  · exact case_of_cap T four length width avoid dense none (b:=none) 0 rfl
      (by simpa only [length,Nat.add_zero] using C13Order45MaxChord.straight T empty)

      (anchors none)
      ((C13ShortReturnAnchorBudget.paid T none).trans_eq (by
        change C13ShortReturnAnchorBudget.charge (clique T.a) (threshold T.a) T.route.length none=anchors none
        rw [length,four]
        rfl))
      C13Order47FourFifteenProfiles.straight
  obtain ⟨P⟩ := hit
  have codeFit : P.code<64 := Finset.mem_range.mp (Finset.mem_filter.mp P.exists_edge).1
  have bounded := C13Order45MaxChord.small P
  rw [show threshold T.a=8 by rw [four];decide] at bounded
  have narrow : G.edgeCountIn (pathSet T).toList≤
      15+(C13Order45MaxChord.candidates 8 15 P.code).length := by
    have estimate := C13Order45MaxChord.paid P
    rw [length,show threshold T.a=8 by rw [four];decide] at estimate
    exact estimate.trans (Nat.add_le_add_left (List.toFinset_card_le _) _)
  have broad := C13SmallCliqueTightChords.paid T 4 length.symm
  rw [length,four] at broad
  have tight : G.edgeCountIn (pathSet T).toList≤15+chords P.code := by
    unfold chords
    rw [←Nat.add_min_add_left]
    exact le_min broad narrow
  have pairing : (some (C13Order45MaxChord.actual P) : Option (C13Order45AnchorProfile.Chord T)).map
      (fun c=>(c.a.val,c.b.val))=some (address P.code) := by
    dsimp [address]
    rw [C13Order45MaxChord.actualLeft P,C13Order45MaxChord.actualRight P,length]
  have boundAnchors : directed G (pathSet T) (cliqueSet T.vertices)≤anchors (some (address P.code)) := by
    apply (C13ShortReturnAnchorBudget.paid T (some (C13Order45MaxChord.actual P))).trans_eq
    rw [pairing,length,congrArg clique four,congrArg threshold four]
    rfl
  exact case_of_cap T four length width avoid dense (some (C13Order45MaxChord.actual P)) _
    pairing tight _ boundAnchors (C13Order47FourFifteenProfiles.withChord ⟨P.code,codeFit⟩ bounded)

#print axioms excludes
end Erdos556External.C13Order47FourFifteen
