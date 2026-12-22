module
import all C13Order47FourFourteenProfiles
import all C13Order47FourFourteenSlots
import all C13Order45FourteenSlots
import all C13Order46ShortClean
import all C13Order47ShortBudget
import all C13ExteriorFourPathBound

/-! Christian Hissibini, private. Close the fourteen-edge return
to a four-clique at order 47 on the actual exterior and its cuts. -/
namespace Erdos556External.C13Order47FourFourteen

open C13Order47FourFourteenProfiles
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
    (length : T.route.length=14) (width : (exterior T).card=28)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount)
    (C : Option (C13Order45AnchorProfile.Chord T)) {b : Option (Nat × Nat)} (chord : Nat)
    (identified : C.map (fun c=>(c.a.val,c.b.val))=b)
    (pathCap : G.edgeCountIn (pathSet T).toList≤14+chord)
    (contact : Nat) (anchors : directed G (pathSet T) (cliqueSet T.vertices)≤contact)
    (profile : Fits (20+chord+contact) (base b) (reached b)) : False := by
  classical
  let W := exterior T
  let M := marked T
  let L := light T
  let rQ := (6 : Nat)
  let E := endpoints G W M rQ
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
  have eSub : E⊆M := Finset.filter_subset _ _
  have eSize := Finset.card_le_card eSub
  have cash : G.edgeCount≤20+chord+contact+G.edgeCountIn W.toList+(∑ z∈W,f z) := by
    have pathFee : G.edgeCountIn (pathSet T).toList≤T.route.length+chord := by
      rw [length]
      exact pathCap
    have all := C13Order47ShortBudget.ledger T pathFee anchors f (fun _=>rfl)
    rw [length,congrArg clique four] at all
    exact all
  have brief : T.route.length≤22 := by omega
  have slotEq (k : Nat) :
      count (threshold T.a) T.route.length k (C.map (fun c=>(c.a.val,c.b.val)))=count 8 14 k b := by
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
    change f z≤3+count 8 14 6 b at byPath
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
  have topLight (z : Fin n) (hz : z∈L) : f z≤5 := by
    have one := one z hz
    have slotCap := C13Order45FourteenSlots.cap T (.inr four) length (lSub hz) avoid
    change (attachments G T.vertices z).card+(slots T.route z).card≤5
    omega
  let H := W.filter (fun z=>(z∈M ∧ 7≤f z) ∨ (z∈L ∧ 5≤f z))
  have hSub : H⊆W := Finset.filter_subset _ _
  have highSlots (z : Fin n) (hz : z∈H) : 4≤(slots T.route z).card := by
    rcases (Finset.mem_filter.mp hz).2 with ⟨mark,big⟩|⟨light,big⟩
    · have n := anchorFee z (mSub mark)
      rw [show clique T.a-1=3 by rw [four];decide] at n
      change 7≤(attachments G T.vertices z).card+(slots T.route z).card at big
      omega
    have n := one z light
    change 5≤(attachments G T.vertices z).card+(slots T.route z).card at big
    omega
  have highFree : C13SmallCliqueMarkedPathBound.Free G H 4 := by
    rintro x y ⟨Q⟩
    have hx := head_mem Q
    have hy := tail_mem Q
    exact C13Order47FourFourteenSlots.noReturn T length four avoid (hSub hx) (hSub hy)
      (highSlots x hx) (highSlots y hy) ⟨Q.path,fun i=>hSub (Q.contained i)⟩
  let V := W\H
  have disHV : Disjoint H V := Finset.disjoint_left.mpr (fun _ h v=>(Finset.mem_sdiff.mp v).2 h)
  have covHV : H∪V=W := Finset.union_sdiff_of_subset hSub
  have hCount := Finset.card_le_card hSub
  have vCount : V.card=28-H.card := (Finset.card_sdiff_of_subset hSub).trans
    (congrArg (fun c=>c-H.card) wSize)
  have vCap := C13SmallCliqueExteriorCaps.paid G V (by omega) avoid
  have hCap := C13SmallCliqueMarkedPathBound.paid G H (by decide : 1≤4) highFree
  have noHigh (x : Fin n) (hx : x∈H) (y : Fin n) (hy : y∈H) :
      ¬Nonempty (On (C12ShortCircumference.relation G) 4 x y (↑(H∪V) : Set (Fin n))) := by
    rintro ⟨Q⟩
    rw [covHV] at Q
    exact C13Order47FourFourteenSlots.noReturn T length four avoid (hSub hx) (hSub hy)
      (highSlots x hx) (highSlots y hy) Q
  have cutWide := (C13ExteriorFourPathBound.cuts G H V disHV noHigh).2
  have totalWide := (liveEdgeSplit%) G H V disHV
  rw [covHV] at totalWide
  have wide : G.edgeCountIn W.toList≤C13SmallCliqueExteriorCaps.cap (28-H.card)+
      3*H.card/2+H.card+2*(28-H.card) := by rw [←vCount];omega
  have charge (z : Fin n) (hz : z∈W) :
      f z≤4+(if z∈M then 2 else 0)+(if z∈H then 1 else 0) := by
    by_cases hm : z∈M
    · by_cases hh : z∈H
      · simpa only [hm,hh,ite_true] using topMark z hm
      have low : f z≤6 := by
        by_contra! large
        exact hh (Finset.mem_filter.mpr ⟨hz,Or.inl ⟨hm,large⟩⟩)
      simpa only [hm,hh,ite_true,ite_false,Nat.add_zero] using low
    have hl : z∈L := Finset.mem_sdiff.mpr ⟨hz,hm⟩
    by_cases hh : z∈H
    · simpa only [hm,hh,ite_true,ite_false,Nat.add_zero] using topLight z hl
    have low : f z≤4 := by
      by_contra! large
      exact hh (Finset.mem_filter.mpr ⟨hz,Or.inr ⟨hl,large⟩⟩)
    simpa only [hm,hh,ite_false,Nat.add_zero] using low
  have budgetAll := Finset.sum_le_sum charge
  have filterM : W.filter (·∈M)=M := by
    ext z
    exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨mSub h,h⟩⟩
  have filterH : W.filter (·∈H)=H := by
    ext z
    exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨hSub h,h⟩⟩
  have markSum : (∑ z∈W, (if z∈M then 2 else 0))=2*M.card := by
    rw [←Finset.sum_filter,filterM,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  have highSum : (∑ z∈W, (if z∈H then 1 else 0))=H.card := by
    rw [←Finset.sum_filter,filterH,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
  have flat : (∑ _z∈W, (4:Nat))=4*W.card := by
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  have allocation : (∑ z∈W, ((4+(if z∈M then 2 else 0))+(if z∈H then 1 else 0)))=
      4*W.card+2*M.card+H.card := by
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,flat,markSum,highSum]
  rw [allocation] at budgetAll
  have feeAll : (∑ z∈W,f z)≤6*M.card+4*L.card+H.card := by omega
  by_cases denseExterior : 184≤G.edgeCountIn W.toList
  · have noSix :=
      (priorTuran% C13Order46ShortLightProfiles Erdos556External.C13Order46ShortLightProfiles.noSix) T
    obtain ⟨D⟩ := C13Order44DenseCut.recruit G W width avoid noSix denseExterior
    let C := C13Order44CleanFee.clean D
    have sizes := Finset.card_union_of_disjoint D.apart
    rw [D.cover,wSize] at sizes
    have table : ∀ i : Fin 29,i.val*(28-i.val)≤196 := by decide +kernel
    have product := table ⟨D.A.card,by omega⟩
    change D.A.card*(28-D.A.card)≤196 at product
    rw [show 28-D.A.card=D.B.card by omega] at product
    have paidEdges := D.product
    change G.edgeCountIn W.toList≤D.A.card*D.B.card at paidEdges
    have defects := C13Order44CleanFee.dirtyCap D
    change (W\C).card≤2*((D.A.card*D.B.card-G.edgeCountIn W.toList)/2) at defects
    have hFee := C13Order47FourFourteenProfiles.fee_le profile
    have markedClean := C13Order46ShortClean.cleanMark T D avoid
    change (M∩C).card≤1 at markedClean
    have markDirty : M\C ⊆ W\C := fun _ hx=>
      Finset.mem_sdiff.mpr ⟨mSub (Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2⟩
    have markCount := Finset.card_le_card markDirty
    have separate : Disjoint (M∩C) (M\C) := Finset.disjoint_left.mpr
      (fun _ hx hy=>(Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hx).2)
    have united : (M∩C)∪(M\C)=M := by
      ext z
      by_cases hz : z∈C <;> simp [hz]
    have markSplit := Finset.card_union_of_disjoint separate
    rw [united] at markSplit
    have hSmall : H.card≤20 := by
      have limits : ∀ i : Fin 29,184≤C13SmallCliqueExteriorCaps.cap (28-i.val)+
          3*i.val/2+i.val+2*(28-i.val)→i.val≤20 := by decide +kernel
      exact limits ⟨H.card,by omega⟩ (denseExterior.trans wide)
    omega
  have sparse : G.edgeCountIn W.toList≤183 := by omega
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
  have cutRoom : 2*(degree T.a-1)≤28 := by rw [four];decide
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
  have cutCap := le_min product cuts
  have top := le_min (le_min sparse wide)
    (fullEdges.le.trans (Nat.add_le_add (Nat.add_le_add mCap turanL) cutCap))
  have refCount : (RamseyC9.edgePairs E.card).length=E.card*(E.card-1)/2 := by
    have eq : ∀ e : Fin 35,(RamseyC9.edgePairs e.val).length=e.val*(e.val-1)/2 := by decide +kernel
    exact eq ⟨E.card,by omega⟩
  have edgeBound : G.edgeCountIn W.toList≤edgeCap M.card E.card H.card := by
    have ck : clique T.a=4 := by rw [four];decide
    have th : threshold T.a=8 := by rw [four];decide
    have dg : degree T.a-1=3 := by rw [four];decide
    dsimp only [d,rQ] at top
    rw [th,ck,refCount,dg,show 3*(28-2*3)+3*3=75 by decide,
      show 3*28+L.card-3*(3+1)=72+L.card by omega] at top
    simp only [edgeCap,show 28-M.card=L.card by omega]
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
  have strict := C13Order47FourFourteenProfiles.strict profile M.card E.card H.card
    (by omega) eSize (by omega) noOne
  rw [score,show 28-M.card=L.card by omega] at strict
  have observed : (∑ z∈W,f z)≤
      min (base b*(M.card-E.card)+reached b*E.card+5*L.card) (6*M.card+4*L.card+H.card) :=
    le_min (by omega) feeAll
  clear * - cash observed edgeBound strict dense
  omega

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (four : T.a=1)
    (length : T.route.length=14) (width : (exterior T).card=28)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount) : False := by
  rcases C13Order45MaxChord.recruit T with empty|hit
  · exact case_of_cap T four length width avoid dense none (b:=none) 0 rfl
      (by simpa only [length,Nat.add_zero] using C13Order45MaxChord.straight T empty)

      (anchors none)
      ((C13ShortReturnAnchorBudget.paid T none).trans_eq (by
        change C13ShortReturnAnchorBudget.charge (clique T.a) (threshold T.a) T.route.length none=anchors none
        rw [length,four]
        rfl))
      C13Order47FourFourteenProfiles.straight
  obtain ⟨P⟩ := hit
  have codeFit : P.code<64 := Finset.mem_range.mp (Finset.mem_filter.mp P.exists_edge).1
  have bounded := C13Order45MaxChord.small P
  rw [show threshold T.a=8 by rw [four];decide] at bounded
  have narrow : G.edgeCountIn (pathSet T).toList≤
      14+(C13Order45MaxChord.candidates 8 14 P.code).length := by
    have estimate := C13Order45MaxChord.paid P
    rw [length,show threshold T.a=8 by rw [four];decide] at estimate
    exact estimate.trans (Nat.add_le_add_left (List.toFinset_card_le _) _)
  have broad := C13SmallCliqueTightChords.paid T 3 length.symm
  rw [length,four] at broad
  have tight : G.edgeCountIn (pathSet T).toList≤14+chords P.code := by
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
    pairing tight _ boundAnchors (C13Order47FourFourteenProfiles.withChord ⟨P.code,codeFit⟩ bounded)

#print axioms excludes
end Erdos556External.C13Order47FourFourteen
