module
import all C13TerminalTriangleProfiles
import all C13Order48To49LongLightCharge
import all C13Order47CleanAtSix
import all C13Order47ShortBudget
import all C13ExteriorFourPathBound

/-! Christian Hissibini, private. Exclude the largest triangular ears at orders 48 and 49. -/
namespace Erdos556External.C13TerminalTriangle

open C13TerminalTriangleProfiles
open C13Order47TriangleFifteenProfiles (mark edgeCap score)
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
open C13Order47LongLightCharge (high)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem excludeReturn {n : Nat} {G : Graph n} (T : Triangular G) (mode : Fin 2)
    (tri : T.a=0) (length : T.route.length=len mode) (avoid : ¬G.ContainsCycle 13)
    {x y : Fin n} (hx : x∈exterior T) (hy : y∈exterior T)
    (xs : 5≤(slots T.route x).card) (ys : 5≤(slots T.route y).card)
    (P : On (C12ShortCircumference.relation G) 4 x y (↑(exterior T) : Set (Fin n))) : False := by
  fin_cases mode
  · exact C13Order47LongContactPaths.noReturn T 0 length tri avoid hx hy xs ys P
  exact C13Order48To49LongContactPaths.noReturn T 0 length tri avoid hx hy xs ys P

private theorem lightPaid {n : Nat} {G : Graph n} (T : Triangular G) (mode : Fin 2)
    (tri : T.a=0) (length : T.route.length=len mode) (avoid : ¬G.ContainsCycle 13)
    (width : (exterior T).card≤34) :
    let W := exterior T
    let L := light T
    let H := high T
    let R := L \ H
    (∑ z∈L,((attachments G T.vertices z).card+(slots T.route z).card))≤5*L.card+H.card ∧
      G.edgeCountIn L.toList≤3*H.card/2+H.card*R.card+SimpleGraph.turanNumber R.card (clique T.a) ∧
      G.edgeCountIn W.toList≤C13SmallCliqueExteriorCaps.cap (W.card-H.card)+
        3*H.card/2+H.card+2*(W.card-H.card) := by
  fin_cases mode
  · obtain ⟨a,b,_,c⟩ := C13Order47LongLightCharge.paid T 0 length tri avoid width
    exact ⟨a,b,c rfl⟩
  obtain ⟨a,b,_,c⟩ := C13Order48To49LongLightCharge.paid T 0 length tri avoid width
  exact ⟨a,b,c rfl⟩

private theorem case_of_cap {n : Nat} {G : Graph n} (T : Triangular G) (mode : Fin 2) (tri : T.a=0)
    (length : T.route.length=len mode) (width : (exterior T).card=28)
    (avoid : ¬G.ContainsCycle 13) (dense : floor mode≤G.edgeCount)
    (C : Option (C13Order45AnchorProfile.Chord T)) {b : Option (Nat × Nat)} (chord : Nat)
    (identified : C.map (fun c=>(c.a.val,c.b.val))=b)
    (pathCap : G.edgeCountIn (pathSet T).toList≤len mode+chord)
    (contact : Nat) (anchors : directed G (pathSet T) (cliqueSet T.vertices)≤contact)
    (profile : Fits mode (3+len mode+chord+contact) (base mode b) (reached mode 4 b) (reached mode 5 b)) : False := by
  classical
  let W := exterior T
  let M := marked T
  let L := light T
  let rQ := (4 : Nat)
  let E := endpoints G W M 4
  let J := endpoints G W M 5
  let H := high T
  let U := L\H
  let K := cliqueSet T.vertices
  let P := pathSet T
  let f (z : Fin n) := (attachments G T.vertices z).card+(slots T.route z).card
  have wSize : W.card=28 := width
  have mSub : M⊆W := Finset.filter_subset _ _
  have lSub : L⊆W := Finset.sdiff_subset
  have mL : Disjoint M L := Finset.disjoint_left.mpr (fun _ s t=>(Finset.mem_sdiff.mp t).2 s)
  have cover : M∪L=W := Finset.union_sdiff_of_subset mSub
  have sizes := Finset.card_union_of_disjoint mL
  rw [cover,wSize] at sizes
  have cash : G.edgeCount≤3+len mode+chord+contact+G.edgeCountIn W.toList+(∑ z∈W,f z) := by
    have pathFee : G.edgeCountIn (pathSet T).toList≤T.route.length+chord := by
      rw [length]
      exact pathCap
    have all := C13Order47ShortBudget.ledger T pathFee anchors f (fun _=>rfl)
    rw [length,congrArg clique tri] at all
    exact all
  have brief : T.route.length≤22 := length.trans_le (by have := mode.isLt;unfold len;omega)
  have slotEq (k : Nat) :
      count (threshold T.a) T.route.length k (C.map (fun c=>(c.a.val,c.b.val)))=count 9 (len mode) k b := by
    rw [identified,length,show threshold T.a=9 by rw [tri];decide]
  have anchorFee (z) (hz : z∈W) : (attachments G T.vertices z).card≤clique T.a-1 :=
    (priorTuran% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
      G T.vertices T.complete T.maximal
      ((priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) hz)
  have onMark (z : Fin n) (hz : z∈M) : f z≤base mode b := by
    have s4 := C13SmallCliqueRowBounds.marked_row T brief hz
    have cs := C13Order45MarkedSlotFee.zero T C hz
    have anchor := (anchorFee z (mSub hz)).trans_eq (show clique T.a-1=2 by rw [tri];decide)
    change (attachments G T.vertices z).card+(slots T.route z).card≤_
    exact Nat.add_le_add anchor (le_min s4 (cs.trans_eq (slotEq 0)))
  have topMark (z : Fin n) (hz : z∈M) : f z≤6 := by
    have one := anchorFee z (mSub hz)
    have two := C13SmallCliqueRowBounds.marked_row T brief hz
    rw [show clique T.a-1=2 by rw [tri];decide] at one
    change (attachments G T.vertices z).card+(slots T.route z).card≤6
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
  by_cases denseExterior : 184≤G.edgeCountIn W.toList
  · have noSix :=
      (priorTuran% C13Order46ShortLightProfiles Erdos556External.C13Order46ShortLightProfiles.noSix) T
    obtain ⟨D⟩ := C13Order44DenseCut.recruit G W width avoid noSix denseExterior
    have pay := C13Order47CleanAtSix.paid D avoid f 6 (by decide) topMark topLight (by
      intro x y hx hy dx dy path
      have xSmall := one x hx
      have ySmall := one y hy
      change 6≤(attachments G T.vertices x).card+(slots T.route x).card at dx
      change 6≤(attachments G T.vertices y).card+(slots T.route y).card at dy
      exact excludeReturn T mode tri length avoid (lSub hx) (lSub hy)
        (by omega) (by omega) path)
    have sizes := Finset.card_union_of_disjoint D.apart
    rw [D.cover,wSize] at sizes
    have table : ∀ i : Fin 29,i.val*(28-i.val)≤196 := by decide +kernel
    have product := table ⟨D.A.card,by omega⟩
    change D.A.card*(28-D.A.card)≤196 at product
    rw [show 28-D.A.card=D.B.card by omega] at product
    have paidEdges := D.product
    change G.edgeCountIn W.toList≤D.A.card*D.B.card at paidEdges
    have defects := C13Order44CleanFee.dirtyCap D
    change (W\C13Order44CleanFee.clean D).card≤2*((D.A.card*D.B.card-G.edgeCountIn W.toList)/2) at defects
    have hFee := C13TerminalTriangleProfiles.fee_le profile
    change (∑ z∈W,f z)≤5*W.card+max (6-5) 1*(W\C13Order44CleanFee.clean D).card+6-3 at pay
    rw [show max (6-5 : Nat) 1=1 by decide,Nat.one_mul] at pay
    rw [wSize] at pay
    unfold floor at dense
    unfold C13TerminalTriangleProfiles.ceiling at hFee
    omega
  have sparse : G.edgeCountIn W.toList≤183 := by omega
  obtain ⟨lightFees,lightEdges,wideEdges⟩ := lightPaid T mode tri length avoid (by omega)
  change (∑ z∈L,f z)≤5*L.card+H.card at lightFees
  have hSub : H⊆L := Finset.filter_subset _ _
  have hSize : H.card≤L.card := Finset.card_le_card hSub
  have uSize : U.card=L.card-H.card := Finset.card_sdiff_of_subset hSub
  have cashFee (q : Nat) (positive : 1≤q) :
      let F := endpoints G W M q
      F.card≤M.card ∧ F.card≠1 ∧ G.edgeCountIn M.toList≤mark q M.card F.card ∧
        (∑ z∈M,f z)≤base mode b*(M.card-F.card)+reached mode q b*F.card := by
    let F := endpoints G W M q
    have sub : F⊆M := Finset.filter_subset _ _
    have small := Finset.card_le_card sub
    have noOne : F.card≠1 := by
      intro eq
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<F.card by omega)
      obtain ⟨xMark,y,yMark,⟨P⟩⟩ := Finset.mem_filter.mp hx
      let reverse : On (C12ShortCircumference.relation G) q y x (↑W : Set (Fin n)) :=
        ⟨P.path.reverse,fun i=>P.contained (Fin.rev i)⟩
      have hy : y∈F := Finset.mem_filter.mpr ⟨yMark,x,xMark,⟨reverse⟩⟩
      have same : x=y := Finset.card_le_one.mp (by omega : F.card≤1) x hx y hy
      have separated : (0 : Fin (q+1))≠Fin.last q := by
        intro h
        have v := congrArg Fin.val h
        simp only [Fin.val_zero,Fin.val_last] at v
        omega
      have ends : P.path.vertex 0=P.path.vertex (Fin.last q) :=
        P.path.first.trans (same.trans P.path.last.symm)
      exact separated (P.path.injective ends)
    have paid := C13Order45ReturnCounts.markedBound G W M mSub q positive
    have refCount : (RamseyC9.edgePairs F.card).length=F.card*(F.card-1)/2 := by
      have eq : ∀ e : Fin 35,(RamseyC9.edgePairs e.val).length=e.val*(e.val-1)/2 := by decide +kernel
      exact eq ⟨F.card,by omega⟩
    change G.edgeCountIn M.toList≤(q-1)*(M.card-F.card)/2+F.card*(M.card-F.card)+
      (RamseyC9.edgePairs F.card).length at paid
    rw [refCount] at paid
    refine ⟨small,noOne,paid,?_⟩
    have onEnd (z : Fin n) (hz : z∈F) : f z≤reached mode q b := by
      have cs := C13Order45MarkedSlotFee.endpoint T C hz
      have anchor := (anchorFee z (mSub (sub hz))).trans_eq (show clique T.a-1=2 by rw [tri];decide)
      have bound := Nat.add_le_add anchor (cs.trans_eq (slotEq q))
      exact le_min (onMark z (sub hz)) bound
    let R := M\F
    have dis : Disjoint F R := Finset.disjoint_left.mpr (fun _ a k=>(Finset.mem_sdiff.mp k).2 a)
    have cover : F∪R=M := Finset.union_sdiff_of_subset sub
    have tally := Finset.sum_union (f:=f) dis
    rw [cover] at tally
    have endFee := Finset.sum_le_sum onEnd
    have tailFee := Finset.sum_le_sum (s:=R) (fun z hz=>onMark z (Finset.sdiff_subset hz))
    simp only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm (F.card),Nat.mul_comm (R.card)] at endFee tailFee
    rw [show R.card=M.card-F.card from Finset.card_sdiff_of_subset sub] at tailFee
    change (∑ z∈M,f z)≤base mode b*(M.card-F.card)+reached mode q b*F.card
    clear * - tally endFee tailFee
    omega
  obtain ⟨eSize,eNe,byE,eFee⟩ := cashFee 4 (by decide)
  obtain ⟨jSize,jNe,byJ,jFee⟩ := cashFee 5 (by decide)
  have fee := le_min (show (∑ z∈M,f z)≤base mode b*(M.card-E.card)+reached mode 4 b*E.card from eFee)
    (show (∑ z∈M,f z)≤base mode b*(M.card-J.card)+reached mode 5 b*J.card from jFee)
  have turanM := C13Order45TuranReturn.inducedCap (r:=clique T.a) G M T.maximal
  have turanL := C13Order45TuranReturn.inducedCap (r:=clique T.a) G L T.maximal
  have free : C13SmallCliqueMarkedPathBound.Free G M 9 := by
    rintro x y ⟨Q⟩
    exact C13Order45ReturnCounts.noMarkedReturn T avoid (by rw [tri];decide) (by decide)
      (head_mem Q) (tail_mem Q) ⟨⟨Q.path,fun i=>mSub (Q.contained i)⟩⟩
  have markEdges := C13SmallCliqueMarkedPathBound.paid G M (by decide : 1≤9) free
  have mTop : G.edgeCountIn M.toList≤4*M.card := by omega
  have mCap := le_min mTop (le_min turanM (le_min byE byJ))
  have cuts := C13Order45CutBound.actual T avoid (by
    have budget : 2*(degree T.a-1)≤28 := by rw [tri];decide
    rw [sizes] at budget
    exact budget)
  let d := degree T.a-1
  change directed G M L≤max (d*(M.card+L.card-2*d)+d*d) (d*(M.card+L.card)+L.card-d*(d+1)) at cuts
  rw [←sizes] at cuts
  have product : directed G M L≤M.card*L.card := by
    rw [directed_rows]
    have each (z : Fin n) (_ : z∈M) : (row G L z).card≤L.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have sum := Finset.sum_le_sum each
    rwa [Finset.sum_const,Nat.nsmul_eq_mul] at sum
  let ordinary := min (M.card*L.card) (max (d*(28-2*d)+d*d) (d*28+L.card-d*(d+1)))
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
  have capLight := C13SmallCliqueExteriorCaps.paid G L (by omega) avoid
  change G.edgeCountIn L.toList≤3*H.card/2+H.card*U.card+SimpleGraph.turanNumber U.card (clique T.a) at lightEdges
  have whole : G.edgeCountIn W.toList≤C13SmallCliqueExteriorCaps.cap (28-H.card)+
      3*H.card/2+H.card+2*(28-H.card) := by
    change G.edgeCountIn W.toList≤C13SmallCliqueExteriorCaps.cap (W.card-H.card)+
      3*H.card/2+H.card+2*(W.card-H.card) at wideEdges
    rw [wSize] at wideEdges
    exact wideEdges
  have fullEdges := (liveEdgeSplit%) G M L mL
  rw [cover] at fullEdges
  have edgeBound : G.edgeCountIn W.toList≤edgeCap M.card E.card J.card H.card := by
    have estimate := le_min (le_min sparse whole) (fullEdges.le.trans
      (Nat.add_le_add (Nat.add_le_add mCap (le_min capLight (le_min turanL lightEdges))) cutCap))
    change G.edgeCountIn M.toList≤min (4*M.card) (min (SimpleGraph.turanNumber M.card (clique T.a))
      (min (mark 4 M.card E.card) (mark 5 M.card J.card))) at mCap
    have ck : clique T.a=3 := by rw [tri];decide
    have dg : degree T.a-1=4 := by rw [tri];decide
    dsimp only [cut,ordinary,d] at estimate
    rw [ck,dg,show 4*(28-2*4)+4*4=96 by decide,
      show 4*28+L.card-4*(4+1)=92+L.card by omega] at estimate
    simpa only [edgeCap,show 28-M.card=L.card by omega,←uSize] using estimate
  have sums := Finset.sum_union (f:=f) mL
  rw [cover] at sums
  have strict := C13TerminalTriangleProfiles.strict profile M.card E.card J.card H.card
    (by omega) eSize jSize (by omega) eNe jNe
  rw [score,show 28-M.card=L.card by omega] at strict
  clear * - cash sums fee lightFees edgeBound strict dense
  omega

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (mode : Fin 2) (tri : T.a=0)
    (length : T.route.length=len mode) (width : (exterior T).card=28)
    (avoid : ¬G.ContainsCycle 13) (dense : floor mode≤G.edgeCount) : False := by
  rcases C13Order45MaxChord.recruit T with empty|hit
  · exact case_of_cap T mode tri length width avoid dense none (b:=none) 0 rfl
      (by simpa only [length,Nat.add_zero] using C13Order45MaxChord.straight T empty)

      (anchors mode none)
      ((C13ShortReturnAnchorBudget.paid T none).trans_eq (by
        change C13ShortReturnAnchorBudget.charge (clique T.a) (threshold T.a) T.route.length none=anchors mode none
        rw [length,tri]
        rfl))
      (C13TerminalTriangleProfiles.straight mode)
  obtain ⟨P⟩ := hit
  have codeFit : P.code<64 := Finset.mem_range.mp (Finset.mem_filter.mp P.exists_edge).1
  have bounded := C13Order45MaxChord.small P
  rw [show threshold T.a=9 by rw [tri];decide] at bounded
  have narrow : G.edgeCountIn (pathSet T).toList≤
      len mode+(C13Order45MaxChord.candidates 9 (len mode) P.code).length := by
    have estimate := C13Order45MaxChord.paid P
    rw [length,show threshold T.a=9 by rw [tri];decide] at estimate
    exact estimate.trans (Nat.add_le_add_left (List.toFinset_card_le _) _)
  have idx : (index mode).val+11=T.route.length := by rw [length];change 5+mode.val+11=16+mode.val;omega
  have broad := C13SmallCliqueTightChords.paid T (index mode) idx
  rw [length,tri] at broad
  have tight : G.edgeCountIn (pathSet T).toList≤len mode+chords mode P.code := by
    unfold chords
    rw [←Nat.add_min_add_left]
    exact le_min broad narrow
  have pairing : (some (C13Order45MaxChord.actual P) : Option (C13Order45AnchorProfile.Chord T)).map
      (fun c=>(c.a.val,c.b.val))=some (address mode P.code) := by
    dsimp [address]
    rw [C13Order45MaxChord.actualLeft P,C13Order45MaxChord.actualRight P,length]
  have boundAnchors : directed G (pathSet T) (cliqueSet T.vertices)≤anchors mode (some (address mode P.code)) := by
    apply (C13ShortReturnAnchorBudget.paid T (some (C13Order45MaxChord.actual P))).trans_eq
    rw [pairing,length,congrArg clique tri,congrArg threshold tri]
    rfl
  exact case_of_cap T mode tri length width avoid dense (some (C13Order45MaxChord.actual P)) _
    pairing tight _ boundAnchors (C13TerminalTriangleProfiles.withChord mode ⟨P.code,codeFit⟩ bounded)

#print axioms excludes
end Erdos556External.C13TerminalTriangle
