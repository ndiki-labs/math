module
import all C13Order47FiveFifteenNumbers
import all C13Order46Dense26
import all C13Order46ShortClean

/-! Christian Hissibini, private. Close the fifteen-edge return
to a five-clique at order 47 on the actual exterior and its cuts. -/
namespace Erdos556External.C13Order47FiveFifteen

open C13Order47FiveFifteenNumbers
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

private theorem case_of_cap {n : Nat} {G : Graph n} (T : Triangular G) (five : T.a=2)
    (length : T.route.length=15) (width : (exterior T).card=26)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount)
    (C : Option (C13Order45AnchorProfile.Chord T)) {b : Option (Nat × Nat)} (chord : Nat)
    (identified : C.map (fun c=>(c.a.val,c.b.val))=b)
    (pathCap : G.edgeCountIn (pathSet T).toList≤15+chord)
    (contact : Nat) (anchors : directed G (pathSet T) (cliqueSet T.vertices)≤contact)
    (checked : ∀ (m : Fin 27) (h : Fin (m.val+1)) (u : Fin (27-m.val)),h.val≠1 → Row m.val h.val u.val)
    (profile : PaidBy (25+chord+contact) (base b) (reached b)) : False := by
  classical
  let W := exterior T
  let M := marked T
  let L := light T
  let rQ := (5 : Nat)
  let E := endpoints G W M rQ
  let H := high T
  let S := L \ H
  let K := cliqueSet T.vertices
  let P := pathSet T
  let f (z : Fin n) := (row G K z).card+(row G P z).card
  have wSize : W.card=26 := width
  have wBound : 26≤34 := by decide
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
  change G.edgeCountIn P.toList≤15+chord at pathCap
  change directed G P K≤contact at anchors
  have cash : G.edgeCount≤25+chord+contact+G.edgeCountIn W.toList+(∑ z∈W,f z) := by
    rw [congrArg clique five] at complete
    change G.edgeCountIn K.toList≤10 at complete
    omega
  have fEq (z : Fin n) : f z=(attachments G T.vertices z).card+(slots T.route z).card := by
    unfold f P K
    rw [(priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.slotCount),
      (priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.anchorCount)]
  have brief : T.route.length≤22 := by omega
  have slotEq (k : Nat) :
      count (threshold T.a) T.route.length k (C.map (fun c=>(c.a.val,c.b.val)))=count 7 15 k b := by
    rw [identified,length,show threshold T.a=7 by rw [five];decide]
  have anchorFee (z) (hz : z∈W) : (attachments G T.vertices z).card≤clique T.a-1 :=
    (priorTuran% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
      G T.vertices T.complete T.maximal
      ((priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) hz)
  have onMark (z : Fin n) (hz : z∈M) : f z≤base b := by
    have s4 := C13SmallCliqueRowBounds.marked_row T brief hz
    have cs := C13Order45MarkedSlotFee.zero T C hz
    have anchor := (anchorFee z (mSub hz)).trans_eq (show clique T.a-1=4 by rw [five];decide)
    rw [fEq]
    exact Nat.add_le_add anchor (le_min s4 (cs.trans_eq (slotEq 0)))
  have onEnd (z : Fin n) (hz : z∈E) : f z≤reached b := by
    have mk := eSub hz
    have cs := C13Order45MarkedSlotFee.endpoint T C hz
    have anchor := (anchorFee z (mSub mk)).trans_eq (show clique T.a-1=4 by rw [five];decide)
    have byPath := Nat.add_le_add anchor (cs.trans_eq (slotEq rQ))
    rw [←fEq] at byPath
    change f z≤4+count 7 15 5 b at byPath
    exact le_min (onMark z mk) byPath
  obtain ⟨lightFees,withinLight,wholeCut⟩ := C13Order47FiveFifteenLight.paid T length five avoid (by omega)
  change (∑ z∈L,((attachments G T.vertices z).card+(slots T.route z).card))≤5*L.card+H.card at lightFees
  have lFee : (∑ z∈L,f z)≤5*L.card+H.card := by simpa only [fEq] using lightFees
  have highSub : H⊆L := Finset.filter_subset _ _
  have sSize : S.card=L.card-H.card := Finset.card_sdiff_of_subset highSub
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
  have first : 1≤threshold T.a := by rw [five];decide
  have last : threshold T.a≤10 := by rw [five];decide
  have qPos : 1≤rQ := by decide
  have cutRoom : 2*(degree T.a-1)≤26 := by rw [five];decide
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
  have capW := C13SmallCliqueExteriorCaps.paid G W (by omega) avoid
  rw [wSize] at capW
  have fullEdges := (liveEdgeSplit%) G M L mL
  rw [cover] at fullEdges
  have mTop : G.edgeCountIn M.toList≤(threshold T.a-1)*M.card/2 := by omega
  have mCap := le_min mTop (le_min turanM reachedEdges)
  have cutCap := le_min product cuts
  have hSize := Finset.card_le_card highSub
  have lCount := Finset.card_le_card lSub
  have capLight := C13SmallCliqueExteriorCaps.paid G L (by omega) avoid
  let em := min ((threshold T.a-1)*M.card/2) (min (SimpleGraph.turanNumber M.card (clique T.a))
    ((rQ-1)*(M.card-E.card)/2+E.card*(M.card-E.card)+(RamseyC9.edgePairs E.card).length))
  let el := min (C13SmallCliqueExteriorCaps.cap L.card) (min (SimpleGraph.turanNumber L.card (clique T.a))
    (H.card/2+H.card*S.card+SimpleGraph.turanNumber S.card (clique T.a)))
  let cut := min (M.card*L.card) (max (d*(26-2*d)+d*d) (d*26+L.card-d*(d+1)))
  let e := G.edgeCountIn W.toList
  have denseCap : e≤max 167 (171-M.card) := by
    by_cases high : 168≤e
    · have noSix : ¬∃ F : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (F i) (F j)=true := by
        have no := T.maximal
        rw [show clique T.a=5 by rw [five];decide] at no
        exact no
      obtain ⟨D⟩ := C13Order46Dense26.recruit G W width avoid noSix high
      let C := C13Order44CleanFee.clean D
      have sums := Finset.card_union_of_disjoint D.apart
      rw [D.cover,wSize] at sums
      have table : ∀ i : Fin 27,i.val*(26-i.val)≤169 := by decide +kernel
      have product := table ⟨D.A.card,by omega⟩
      change D.A.card*(26-D.A.card)≤169 at product
      rw [show 26-D.A.card=D.B.card by omega] at product
      have possible := D.product
      change e≤D.A.card*D.B.card at possible
      have dirt := C13Order44CleanFee.dirtyCap D
      change (W\C).card≤2*((D.A.card*D.B.card-e)/2) at dirt
      have none : (W\C).card=0 := by omega
      have includeW : W⊆C := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp none)
      have count := C13Order46ShortClean.cleanMark T D avoid
      change (M∩C).card≤1 at count
      rw [Finset.inter_eq_left.mpr (mSub.trans includeW)] at count
      exact (show e≤171-M.card by omega).trans (Nat.le_max_right _ _)
    exact (show e≤167 by omega).trans (Nat.le_max_left _ _)
  let global := min 169 (min (max 167 (171-M.card))
    (C13SmallCliqueExteriorCaps.cap (26-H.card)+(26-H.card)+H.card/2))
  have total : e≤min global (em+cut+el) := by
    have leftBound : G.edgeCountIn L.toList≤el := le_min capLight (le_min turanL withinLight)
    have eParts := fullEdges.le.trans
      (Nat.add_le_add (Nat.add_le_add (show G.edgeCountIn M.toList≤em from mCap) leftBound)
        (show directed G M L≤cut from cutCap))
    change e≤169 at capW
    change e≤C13SmallCliqueExteriorCaps.cap (W.card-H.card)+(W.card-H.card)+H.card/2 at wholeCut
    rw [wSize] at wholeCut
    exact le_min (le_min capW (le_min denseCap wholeCut)) (by change G.edgeCountIn W.toList≤_;omega)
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
  let m : Fin 27 := ⟨M.card,by omega⟩
  let h : Fin (m.val+1) := ⟨E.card,by change E.card<M.card+1;omega⟩
  let u : Fin (27-m.val) := ⟨H.card,by change H.card<27-M.card;omega⟩
  have numeric := checked m h u noOne
  change score 47 8 6 M.card E.card H.card<389 ∧ score 50 8 4 M.card E.card H.card<389 ∧
    score 53 7 4 M.card E.card H.card<389 ∧ score 56 6 4 M.card E.card H.card<389 at numeric
  have refCount : (RamseyC9.edgePairs E.card).length=E.card*(E.card-1)/2 := by
    have eq : ∀ e : Fin 35,(RamseyC9.edgePairs e.val).length=e.val*(e.val-1)/2 := by decide +kernel
    exact eq ⟨E.card,by omega⟩
  have ck : clique T.a=5 := by rw [five];decide
  have th : threshold T.a=7 := by rw [five];decide
  have dg : degree T.a-1=3 := by rw [five];decide
  have lightCount : 26-M.card=L.card := by omega
  have edgeCeiling : e≤exteriorCap M.card E.card H.card := by
    dsimp only [em,el,cut,d,rQ,global] at total
    rw [ck,th,refCount,dg,show (7-1)*M.card/2=3*M.card by omega,
      show (5-1)*(M.card-E.card)/2=2*(M.card-E.card) by omega,
      show 3*(26-2*3)+3*3=69 by decide,
      show 3*26+L.card-3*(3+1)=66+L.card by omega] at total
    simpa only [exteriorCap,lightCount,←sSize] using total
  have accounting : G.edgeCount≤25+chord+contact+e+
      base b*(M.card-E.card)+reached b*E.card+5*L.card+H.card := by
    change G.edgeCount≤25+chord+contact+e+(∑ z∈W,f z) at cash
    clear * - cash fee sums endFee tailFee lFee
    omega
  have impossible {g a b' : Nat} (first : 25+chord+contact≤g)
      (second : base b≤a) (third : reached b≤b')
      (last : score g a b' M.card E.card H.card<389) : False := by
    have term₁ := Nat.mul_le_mul_right (M.card-E.card) second
    have term₂ := Nat.mul_le_mul_right E.card third
    simp only [score,lightCount] at last
    clear * - dense accounting edgeCeiling last term₁ term₂ first
    omega
  rcases profile with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · exact impossible a b c numeric.1
  · exact impossible a b c numeric.2.1
  · exact impossible a b c numeric.2.2.1
  exact impossible a b c numeric.2.2.2

theorem excludes_of_budget {n : Nat} {G : Graph n} (T : Triangular G) (five : T.a=2)
    (length : T.route.length=15) (width : (exterior T).card=26)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount)
    (checked : ∀ (m : Fin 27) (h : Fin (m.val+1)) (u : Fin (27-m.val)),h.val≠1 → Row m.val h.val u.val)
    (cases : ∀ c : Fin 64,C13Order45MaxChord.skip c.val≤5 →
      PaidBy (25+chordCap c.val+fee c.val) (base (some (shape c.val))) (reached (some (shape c.val)))) : False := by
  have standard := C13Order46AnchorsByEnds.sixteen T five length
  rcases C13Order45MaxChord.recruit T with empty|hit
  · exact case_of_cap T five length width avoid dense none (b:=none) 0 rfl
      (by simpa only [length,Nat.add_zero] using C13Order45MaxChord.straight T empty)
      22 standard checked (by decide +kernel)
  obtain ⟨P⟩ := hit
  have codeFit : P.code<64 := Finset.mem_range.mp (Finset.mem_filter.mp P.exists_edge).1
  have bounded := C13Order45MaxChord.small P
  rw [show threshold T.a=7 by rw [five];decide] at bounded
  have narrow : G.edgeCountIn (pathSet T).toList≤
      15+(C13Order45MaxChord.candidates 7 15 P.code).length := by
    have estimate := C13Order45MaxChord.paid P
    rw [length,show threshold T.a=7 by rw [five];decide] at estimate
    exact estimate.trans (Nat.add_le_add_left (List.toFinset_card_le _) _)
  have broad := C13SmallCliqueTightChords.paid T 4 length.symm
  rw [length,five] at broad
  have tight : G.edgeCountIn (pathSet T).toList≤15+chordCap P.code := by
    unfold chordCap
    rw [←Nat.add_min_add_left]
    exact le_min broad narrow
  have pairing : (some (C13Order45MaxChord.actual P) : Option (C13Order45AnchorProfile.Chord T)).map
      (fun c=>(c.a.val,c.b.val))=some (shape P.code) := by
    dsimp [shape]
    rw [C13Order45MaxChord.actualLeft P,C13Order45MaxChord.actualRight P,length]
  have anchors : directed G (pathSet T) (cliqueSet T.vertices)≤fee P.code := by
    unfold fee
    split
    · exact C13Order47FiveFifteenAnchors.pay five length P (by assumption)
    exact standard
  exact case_of_cap T five length width avoid dense (some (C13Order45MaxChord.actual P)) _
    pairing tight _ anchors checked (cases ⟨P.code,codeFit⟩ bounded)

#print axioms excludes_of_budget
end Erdos556External.C13Order47FiveFifteen
