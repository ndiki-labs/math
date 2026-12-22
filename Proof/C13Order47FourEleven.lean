module
import all C13Order46FourElevenIncidence
import all C13Order46FourElevenAnchors
import all C13Order46FourElevenDenseBudget
import all C13Order47FourElevenDense
import all C13Order47ElevenChordDebits
import all C13Order47ElevenAnchorDebits
import all C13Order47ElevenStraightAnchors
import all C13Order47FourElevenProfiles
import all C13TwoStepEndpointBudget
import all C13Order47MarkedEightCap

/-! Christian Hissibini, private. Exclude the eleven-edge return
to a four-clique in the actual dense block of order 47. -/
namespace Erdos556External.C13Order47FourEleven

open RamseyC12 C12CliqueExteriorPaths C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked light degree)
open C13SmallCliqueMarkedBlocks (clique threshold)
open C13SmallCliqueEarGeometry (slots)
open C13SmallCliqueChordCap (pathSet present)
open C13CliqueNineShortBudget (cliqueSet)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed symmetric diagonal)
open C12ShortCircumference (relation)
open C13Order45MarkedSlotFee (count)
open C13Order45ReturnCounts (endpoints)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

open C13Order43MotifEmbedding (ModeOf)
open C13Order43MotifPaid (support contactCount)
open C13Order46FourElevenIncidence (high)
open C13Order46FourElevenAnchors (shape admissibleCode)
open C13SmallCliqueExteriorCaps (paid)
open C13Order47FourElevenProfiles

private noncomputable def sixSide {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 2) :=
  (high v).filter (fun z=>5≤(support v z).length)

private theorem sparseCase {n : Nat} {G : Graph n} (T : Triangular G) (four : T.a=1)
    (length : T.route.length=11) (width : (exterior T).card=31)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount)
    (i : Fin 4)
    (C : Option (C13Order45AnchorProfile.Chord T)) {b : Option (Nat × Nat)} (chord : Nat)
    (identified : C.map (fun c=>(c.a.val,c.b.val))=b)
    (pathCap : G.edgeCountIn (pathSet T).toList≤11+chord)
    (anchorFee : Nat) (anchors : directed G (pathSet T) (cliqueSet T.vertices)≤anchorFee)
    (budget : 17+chord+anchorFee≤core i) (contact : endFee (query i) b≤endCap i) : False := by
  classical
  let W := exterior T
  let M := marked T
  let L := light T
  let q := query i
  let E := endpoints G W M q
  let K := cliqueSet T.vertices
  let P := pathSet T
  let v : ModeOf T 2 := ⟨length.symm,by rw [four];decide⟩
  let f (z : Fin n) := (support v z).length
  let H := high v
  let Z := sixSide v
  let R := L\H
  let S := W\Z
  let W₀ := W\H
  let Y := H\Z
  have wSize : W.card=31 := width
  have ck : clique T.a=4 := by rw [four];decide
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
    rw [directed_rows]
    exact Finset.sum_congr rfl (fun z _=>(contactCount v z).symm)
  have key : K.card=clique T.a := by
    change (Finset.univ.map T.vertices).card=clique T.a
    rw [Finset.card_map,Finset.card_univ,Fintype.card_fin]
  have complete := C13CliqueNineShortBudget.edges_cap G K
  rw [key,ck] at complete
  change G.edgeCountIn K.toList≤6 at complete
  change directed G P K≤anchorFee at anchors
  rw [cuts] at ledger
  change G.edgeCountIn P.toList≤11+chord at pathCap
  have cash : G.edgeCount≤17+chord+anchorFee+G.edgeCountIn W.toList+(∑ z∈W,f z) := by omega
  have fEq (z : Fin n) : f z=(attachments G T.vertices z).card+(slots T.route z).card := by
    change (support v z).length=_
    rw [contactCount]
    change (row G (K∪P) z).card=_
    have rows : row G (K∪P) z=row G K z∪row G P z := by
      ext i
      simp only [row,Finset.mem_filter,Finset.mem_union]
      tauto
    have apartRows : Disjoint (row G K z) (row G P z) :=
      kP.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [rows,Finset.card_union_of_disjoint apartRows]
    unfold P K
    rw [(priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.slotCount),
      (priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.anchorCount)]
  have onMark (z : Fin n) (hz : z∈M) : f z≤5 :=
    C13Order45FourElevenMotif.markFee v hz avoid
  have onEnd (z : Fin n) (hz : z∈E) : f z≤endFee q b := by
    have mk := eSub hz
    have cs := C13Order45MarkedSlotFee.endpoint T C hz
    rw [identified,length,show threshold T.a=8 by rw [four];decide] at cs
    have anchorsZ :=
      (priorTuran% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
        G T.vertices T.complete T.maximal
        ((priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) (mSub mk))
    have aux : clique T.a-1=3 := congrArg (fun i : Nat=>i-1) ck
    rw [aux] at anchorsZ
    unfold endFee
    exact le_min (onMark z mk) (by rw [fEq];omega)
  have exteriorCap (X : Finset (Fin n)) (inside : X⊆W) : G.edgeCountIn X.toList≤cap X.card := by
    unfold cap
    by_cases h : 27≤X.card
    · rw [ite_eq_left h]
      exact Nat.le_sub_one_of_lt (C13Order47FourElevenDense.hereditary T four length width avoid dense X inside h)
    rw [ite_eq_right h]
    exact paid G X ((Finset.card_le_card inside).trans (by omega)) avoid
  let U := M\E
  have disU : Disjoint E U := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have coverU : E∪U=M := Finset.union_sdiff_of_subset eSub
  have splitU := Finset.sum_union (f:=f) disU
  rw [coverU] at splitU
  have uSize : U.card=M.card-E.card := Finset.card_sdiff_of_subset eSub
  have endPay := Finset.sum_le_sum onEnd
  have tailPay := Finset.sum_le_sum (s:=U) (fun z hz=>onMark z (Finset.sdiff_subset hz))
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at endPay tailPay
  rw [uSize,Nat.mul_comm] at tailPay
  rw [Nat.mul_comm] at endPay
  have hSub : H⊆L := Finset.filter_subset _ _
  have zSub : Z⊆H := Finset.filter_subset _ _
  have zW := zSub.trans (hSub.trans lSub)
  have zS : Disjoint Z S := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have zCover : Z∪S=W := Finset.union_sdiff_of_subset zW
  have hR : Disjoint H R := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have hCover : H∪R=L := Finset.union_sdiff_of_subset hSub
  have lSize := Finset.card_union_of_disjoint hR
  rw [hCover] at lSize
  have noFive := T.maximal
  rw [ck] at noFive
  have turan (X : Finset (Fin n)) := C13Order45TuranReturn.inducedCap (r:=4) G X noFive
  have hW := hSub.trans lSub
  have cutZ (X : Finset (Fin n)) (sub : X⊆W) : directed G Z X≤X.card := by
    rw [symmetric G Z X,directed_rows]
    have once (r : Fin n) (hr : r∈X) : (row G Z r).card≤1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      by_contra ne
      obtain ⟨inX,edgeX⟩ := Finset.mem_filter.mp hx
      obtain ⟨inY,edgeY⟩ := Finset.mem_filter.mp hy
      obtain ⟨_,fx⟩ := Finset.mem_filter.mp inX
      obtain ⟨_,fy⟩ := Finset.mem_filter.mp inY
      let P := (priorTuran% C13SixMarkedReturnDebits Erdos556External.C13SixMarkedReturnDebits.pathTwo)
        W (zW inX) (sub hr) (zW inY) ne ((relation G).symmetric edgeX) edgeY
      exact C13Order45FourElevenMotif.noTwo v avoid (hSub (zSub inX)) (hSub (zSub inY)) fx fy P
    have total := Finset.sum_le_sum once
    rwa [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at total
  have isolate (X : Finset (Fin n)) (sub : X⊆H) : directed G Z X=0 := by
    unfold directed
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    obtain ⟨_,fx⟩ := Finset.mem_filter.mp hx
    obtain ⟨yL,fy⟩ := Finset.mem_filter.mp (sub hy)
    exact ite_eq_right (C13Order45FourElevenMotif.noEdge v avoid (hSub (zSub hx)) yL fx fy)
  have emptyZ : G.edgeCountIn Z.toList=0 := by
    have no := isolate Z zSub
    rw [diagonal] at no
    omega
  have ySub : Y⊆H := Finset.sdiff_subset
  have disY : Disjoint Z Y := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have covY : Z∪Y=H := Finset.union_sdiff_of_subset zSub
  have ySize : Y.card=H.card-Z.card := Finset.card_sdiff_of_subset zSub
  have freeY : C13SmallCliqueMarkedPathBound.Free G Y 4 := by
    rintro x y ⟨P⟩
    exact C13Order46FourElevenIncidence.forbiddenFour v avoid (ySub (head_mem P)) (ySub (tail_mem P))
      ⟨P.path,fun i=>hW (ySub (P.contained i))⟩ (ySub (P.contained 2))
  have yPaid := C13SmallCliqueMarkedPathBound.paid G Y (by decide : 1≤4) freeY
  have hSplit := (liveEdgeSplit%) G Z Y disY
  rw [covY,emptyZ,Nat.zero_add,isolate Y ySub,Nat.add_zero] at hSplit
  have eH : G.edgeCountIn H.toList≤ insideHigh H.card Z.card := by
    have live := exteriorCap H hW
    have count := turan Y
    rw [ySize] at count yPaid
    unfold insideHigh
    exact le_min live (le_min (by omega) (hSplit.le.trans count))
  have dis₀ : Disjoint H W₀ := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have cover₀ : H∪W₀=W := Finset.union_sdiff_of_subset hW
  have coverS : Y∪W₀=S := by
    show H\Z ∪ W₀ = W\Z
    rw [←cover₀,Finset.union_sdiff_distrib]
    have eq : W₀\Z=W₀ := by
      ext i
      exact ⟨fun hi=>Finset.sdiff_subset hi,fun hi=>Finset.mem_sdiff.mpr
        ⟨hi,fun hz=>Finset.disjoint_left.mp dis₀ (zSub hz) hi⟩⟩
    rw [eq]
  have sSize : S.card=31-Z.card := by
    rw [show S.card=W.card-Z.card from Finset.card_sdiff_of_subset zW,wSize]
  have w₀Size : W₀.card=31-H.card := by
    rw [show W₀.card=W.card-H.card from Finset.card_sdiff_of_subset hW,wSize]
  have eSplit := (liveEdgeSplit%) G Z S zS
  rw [zCover,emptyZ,Nat.zero_add] at eSplit
  have fromZ : G.edgeCountIn W.toList≤cap (31-Z.card)+(31-H.card) := by
    rw [←sSize,←w₀Size,eSplit]
    apply Nat.add_le_add (exteriorCap S Finset.sdiff_subset)
    have parts : directed G Z S=directed G Z Y+directed G Z W₀ := by
      rw [←coverS,symmetric G Z (Y∪W₀),directed_rows,
        Finset.sum_union (dis₀.mono ySub (fun _ h=>h)),←directed_rows,←directed_rows,
        symmetric G Y Z,symmetric G W₀ Z]
    rw [parts,isolate Y ySub,Nat.zero_add]
    exact cutZ W₀ Finset.sdiff_subset
  have hCut (B : Finset (Fin n)) (dis : Disjoint H B) (fits : B⊆W) :
      directed G H B≤H.card+2*B.card :=
    C13Order46FourElevenIncidence.cut v avoid H B dis (fun _ h=>h) fits
  have fromH : G.edgeCountIn W.toList≤cap (31-H.card)+insideHigh H.card Z.card+H.card+2*(31-H.card) := by
    have split := (liveEdgeSplit%) G H W₀ dis₀
    rw [cover₀] at split
    have raw := exteriorCap W₀ Finset.sdiff_subset
    have cut := hCut W₀ dis₀ Finset.sdiff_subset
    rw [w₀Size] at raw cut
    rw [split]
    exact Nat.add_le_add (Nat.add_le_add eH raw) cut |>.trans_eq (by ac_rfl)
  have cutHL : directed G H R≤H.card*R.card := by
    rw [directed_rows]
    have each (z : Fin n) (_ : z∈H) : (row G R z).card≤R.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have sum := Finset.sum_le_sum each
    rwa [Finset.sum_const,Nat.nsmul_eq_mul] at sum
  have lSplit := (liveEdgeSplit%) G H R hR
  rw [hCover] at lSplit
  have smallR := le_min (exteriorCap R (Finset.sdiff_subset.trans lSub)) (turan R)
  have cutFinal := le_min (hCut R hR (Finset.sdiff_subset.trans lSub)) cutHL
  have lowL := lSplit.le.trans (Nat.add_le_add (Nat.add_le_add eH smallR) cutFinal)
  have lCap := le_min (exteriorCap L lSub) (le_min (turan L) lowL)
  have free : C13SmallCliqueMarkedPathBound.Free G M 8 := by
    rintro x y ⟨Q⟩
    exact C13Order45ReturnCounts.noMarkedReturn T avoid (by rw [four];decide) (by decide)
      (head_mem Q) (tail_mem Q) ⟨⟨Q.path,fun i=>mSub (Q.contained i)⟩⟩
  have edgeM := C13Order47MarkedEightCap.paid G M free noFive
  have qCases : q=2 ∨ q=3 := by fin_cases i <;> decide
  have qPositive : 1≤q := by omega
  have reached := C13Order45ReturnCounts.markedBound G W M mSub q qPositive
  have leaves := C13TwoStepEndpointBudget.paid G W M L mSub lSub
  have reachedCap :
      G.edgeCountIn M.toList ≤ (q-1)*(M.card-E.card)/2+
        (if q=2 then E.card else E.card*(M.card-E.card))+(RamseyC9.edgePairs E.card).length := by
    rcases qCases with h|h
    · dsimp only [E]
      rw [h,ite_eq_left rfl]
      simpa only [show (2:Nat)-1=1 by decide,Nat.one_mul] using leaves.1
    simpa only [E,h,show (3:Nat)≠2 by decide,ite_false] using reached
  have mCap := le_min (exteriorCap M mSub) (le_min edgeM (le_min (turan M) reachedCap))
  have ordinary := C13Order45CutBound.actual T avoid (by rw [four];change 6≤M.card+L.card;omega)
  change directed G M L≤max ((degree T.a-1)*(M.card+L.card-2*(degree T.a-1))+
    (degree T.a-1)*(degree T.a-1)) ((degree T.a-1)*(M.card+L.card)+L.card-
    (degree T.a-1)*(degree T.a-1+1)) at ordinary
  rw [←sizes,four] at ordinary
  change directed G M L≤max 84 (93+L.card-12) at ordinary
  rw [show 93+L.card-12=81+L.card by omega] at ordinary
  have product : directed G M L≤M.card*L.card := by
    rw [directed_rows]
    have each (z : Fin n) (_ : z∈M) : (row G L z).card≤L.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have sum := Finset.sum_le_sum each
    rwa [Finset.sum_const,Nat.nsmul_eq_mul] at sum
  have longCut : directed G M L≤
      min (max 84 (81+L.card)) (if q=2 then max 1 E.card*L.card else max 84 (81+L.card)) := by
    apply le_min ordinary
    rcases qCases with h|h
    · simpa only [E,h,ite_true] using leaves.2
    simpa only [h,show (3:Nat)≠2 by decide,ite_false] using ordinary
  have cutCap := le_min product longCut
  have split := (liveEdgeSplit%) G M L mL
  rw [cover] at split
  have combined := split.le.trans (Nat.add_le_add (Nat.add_le_add mCap lCap) cutCap)
  have fullCap : G.edgeCountIn W.toList≤226 := by
    have := exteriorCap W Finset.Subset.rfl
    simpa only [wSize,show cap 31=226 by decide] using this
  have bill := le_min fullCap (le_min fromZ (le_min fromH combined))
  have localFee (z : Fin n) (hz : z∈H) : f z≤4+(if z∈Z then 2 else 0) := by
    by_cases inZ : z∈Z
    · simpa [inZ,f,show C13Order43MotifModel.cap 2=6 by decide] using
        C13Order43MotifPaid.row_le v (lSub (hSub hz)) avoid
    · simp [inZ]
      by_contra! too
      exact inZ (Finset.mem_filter.mpr ⟨hz,too⟩)
  have tall := Finset.sum_le_sum localFee
  have zEq : H.filter (·∈Z)=Z := by
    ext z
    exact ⟨fun hz=>(Finset.mem_filter.mp hz).2,fun hz=>Finset.mem_filter.mpr ⟨zSub hz,hz⟩⟩
  rw [Finset.sum_add_distrib,←Finset.sum_filter,zEq] at tall
  have low := Finset.sum_le_sum (s:=R) (fun z hz=>(show f z≤3 by
    by_contra! too
    obtain ⟨inL,notHigh⟩ := Finset.mem_sdiff.mp hz
    exact notHigh (Finset.mem_filter.mpr ⟨inL,too⟩)))
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at tall low
  have total := Finset.sum_union (f:=f) mL
  rw [cover] at total
  have lightFee := Finset.sum_union (f:=f) hR
  rw [hCover] at lightFee
  have fitH := Finset.card_le_card hSub
  have fitZ := Finset.card_le_card zSub
  let m : Fin 32 := ⟨M.card,by omega⟩
  let u : Fin (m.val+1) := ⟨E.card,by change E.card<M.card+1;exact Nat.lt_succ_of_le eSize⟩
  let h : Fin (32-m.val) := ⟨H.card,by change H.card<32-M.card;omega⟩
  let z : Fin (h.val+1) := ⟨Z.card,by change Z.card<H.card+1;exact Nat.lt_succ_of_le fitZ⟩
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
  have numbers := checkedRow m i u h z only
  change score i M.card E.card H.card Z.card<389 at numbers
  have rawbill : G.edgeCountIn W.toList≤exteriorBound q M.card E.card H.card Z.card := by
    dsimp only [exteriorBound]
    rw [show 31-M.card=L.card by omega,show L.card-H.card=R.card by omega]
    exact bill
  change G.edgeCountIn W.toList≤exteriorBound (query i) M.card E.card H.card Z.card at rawbill
  change (∑ z∈E,f z)≤endFee (query i) b*E.card at endPay
  have monotone := Nat.mul_le_mul_right E.card contact
  unfold score at numbers
  rw [show 31-M.card-H.card=R.card by omega] at numbers
  clear * - cash rawbill total lightFee tall low endPay tailPay splitU monotone budget numbers dense
  omega

theorem excludes_chord {n : Nat} {G : Graph n} (T : Triangular G) (four : T.a=1)
    (length : T.route.length=11) (width : (exterior T).card=31)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount) (P : C13Order45MaxChord.Pick T) : False := by
  have codeFit : P.code<64 := Finset.mem_range.mp (Finset.mem_filter.mp P.exists_edge).1
  have bounded := C13Order45MaxChord.small P
  rw [show threshold T.a=8 by rw [four];decide] at bounded
  have valid : admissibleCode P.code := .inr ⟨codeFit,bounded⟩
  have narrow : G.edgeCountIn (pathSet T).toList≤
      11+(C13Order45MaxChord.candidates 8 11 P.code).length := by
    have estimate := C13Order45MaxChord.paid P
    rw [length,show threshold T.a=8 by rw [four];decide] at estimate
    exact estimate.trans (Nat.add_le_add_left (List.toFinset_card_le _) _)
  have broad := C13SmallCliqueTightChords.paid T 0 length.symm
  rw [length,four] at broad
  have tight : G.edgeCountIn (pathSet T).toList≤11+chordFee P.code := by
    unfold chordFee
    split
    · rename_i h
      exact C13Order47ElevenChordDebits.paid P four length h
    rw [←Nat.add_min_add_left]
    exact le_min broad narrow
  have pairing : (some (C13Order45MaxChord.actual P) : Option (C13Order45AnchorProfile.Chord T)).map
      (fun x=>(x.a.val,x.b.val))=shape P.code := by
    unfold shape
    rw [ite_eq_right (by omega)]
    dsimp
    rw [C13Order45MaxChord.actualLeft P,C13Order45MaxChord.actualRight P,length]
  have anchors : directed G (pathSet T) (cliqueSet T.vertices)≤anchorCap P.code := by
    unfold anchorCap
    split
    · rename_i h
      exact C13Order47ElevenAnchorDebits.paid four length _ _ h pairing
    exact C13Order46FourElevenAnchors.paid four length _ _ valid pairing
  obtain ⟨i,budget,contact⟩ := profiles ⟨P.code,codeFit⟩ bounded
  exact sparseCase T four length width avoid dense i (some (C13Order45MaxChord.actual P)) _
    pairing tight _ anchors budget contact

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (four : T.a=1)
    (length : T.route.length=11) (width : (exterior T).card=31)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount) : False := by
  rcases C13Order45MaxChord.recruit T with empty|hit
  · have anchors := C13Order47ElevenStraightAnchors.paid T four length avoid
    have edgeCap : G.edgeCountIn (pathSet T).toList≤11+0 := by
      simpa only [length,Nat.add_zero] using C13Order45MaxChord.straight T empty
    exact sparseCase T four length width avoid dense 2 none (b:=none) 0 rfl edgeCap 18 anchors
      (by decide) (by decide)
  obtain ⟨P⟩ := hit
  exact excludes_chord T four length width avoid dense P

#print axioms excludes
end Erdos556External.C13Order47FourEleven
