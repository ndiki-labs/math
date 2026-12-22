module
import all C13Order46TriangleFourteen
import all C13Order45Dense30
import all C13Order47TriangleThirteenContacts
import all C13Order47TriangleThirteenIncidence
import all C13Order47TriangleThirteenChordLights
import all C13TwoStepEndpointBudget
import all C13Order46TriangleThirteenIncidence
import all C13Order46ThreeContactBudget

/-! Christian Hissibini, private. The thirteen-edge triangular return:
charge the four-edge marked endpoints and the high light incidences. -/
namespace Erdos556External.C13Order47TriangleThirteen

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

open C13Order44CrownEmbedding (ModeOf)
open C13Order44CrownPaid (support contactCount)
open C13Order46TriangleThirteenIncidence (high six)
open C13SmallCliqueExteriorCaps (cap paid)
open C13Order47TriangleThirteenProfiles

private theorem sparseCase {n : Nat} {G : Graph n} (T : Triangular G) (tri : T.a=0)
    (length : T.route.length=13) (width : (exterior T).card=30)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount)
    (capW : G.edgeCountIn (exterior T).toList≤211) (i : Fin 12)
    (chord : Nat) (pathCap : G.edgeCountIn (pathSet T).toList≤13+chord)
    (basic : 16+chord+directed G (pathSet T) (cliqueSet T.vertices)≤(budget i).fixed)
    (allMark : ∀ z∈marked T,C13Order47TriangleThirteenContacts.fee T z≤(budget i).anyMark)
    (allEnd : ∀ z∈endpoints G (exterior T) (marked T) (budget i).q,
      C13Order47TriangleThirteenContacts.fee T z≤(budget i).reached)
    (withChord : (budget i).chorded=true→Nonempty (C13Order45MaxChord.Pick T)) : False := by
  classical
  let W := exterior T
  let M := marked T
  let L := light T
  let q := (budget i).q
  let E := endpoints G W M q
  let K := cliqueSet T.vertices
  let P := pathSet T
  let v : ModeOf T 2 := ⟨length.symm,by rw [tri];decide⟩
  let f (z : Fin n) := (support v z).length
  let H := high v
  let Z := six v
  let R := L\H
  let S := W\Z
  have wSize : W.card=30 := width
  have ck : clique T.a=3 := by rw [tri];decide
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
  change G.edgeCountIn K.toList≤3 at complete
  rw [cuts] at ledger
  change G.edgeCountIn P.toList≤13+chord at pathCap
  change 16+chord+directed G P K≤(budget i).fixed at basic
  have cash : G.edgeCount≤(budget i).fixed+G.edgeCountIn W.toList+(∑ z∈W,f z) := by
    clear * - ledger basic pathCap complete
    omega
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
  have onMark (z : Fin n) (hz : z∈M) : f z≤(budget i).anyMark :=
    (fEq z).trans_le (allMark z hz)
  have onEnd (z : Fin n) (hz : z∈E) : f z≤(budget i).reached :=
    (fEq z).trans_le (allEnd z hz)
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
  have sSize : S.card=30-Z.card := by
    rw [show S.card=W.card-Z.card from Finset.card_sdiff_of_subset zW,wSize]
  have noFour := T.maximal
  rw [ck] at noFour
  have turan (X : Finset (Fin n)) := C13Order45TuranReturn.inducedCap (r:=3) G X noFour
  have stable (X : Finset (Fin n)) (sub : X⊆H) : G.edgeCountIn X.toList=0 := by
    have empty : directed G X X=0 := by
      unfold directed
      apply Finset.sum_eq_zero
      intro x hx
      apply Finset.sum_eq_zero
      intro y hy
      obtain ⟨xL,fx⟩ := Finset.mem_filter.mp (sub hx)
      obtain ⟨yL,fy⟩ := Finset.mem_filter.mp (sub hy)
      exact ite_eq_right (C13Order45TriangleThirteenMotif.noFiveEdge v avoid xL yL fx fy)
    rw [diagonal] at empty
    omega
  have cutHL : directed G H R≤H.card*R.card := by
    rw [directed_rows]
    have each (z : Fin n) (_ : z∈H) : (row G R z).card≤R.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have sum := Finset.sum_le_sum each
    rwa [Finset.sum_const,Nat.nsmul_eq_mul] at sum
  have lSplit := (liveEdgeSplit%) G H R hR
  rw [hCover,stable H (fun _ hx=>hx),Nat.zero_add] at lSplit
  have lCap := le_min (paid G L (by omega) avoid) (le_min (turan L)
    (show G.edgeCountIn L.toList≤SimpleGraph.turanNumber R.card 3+H.card*R.card from by
      rw [lSplit]
      exact Nat.add_le_add (turan R) cutHL))
  have free : C13SmallCliqueMarkedPathBound.Free G M 9 := by
    rintro x y ⟨Q⟩
    exact C13Order45ReturnCounts.noMarkedReturn T avoid (by rw [tri];decide) (by decide)
      (head_mem Q) (tail_mem Q) ⟨⟨Q.path,fun j=>mSub (Q.contained j)⟩⟩
  have markEdges := C13SmallCliqueMarkedPathBound.paid G M (by decide : 1≤9) free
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
  have mTop : G.edgeCountIn M.toList≤4*M.card := by omega
  have mCap := le_min mTop (le_min (turan M) reached)
  have ordinary := C13Order45CutBound.actual T avoid (by rw [←sizes,tri];decide)
  change directed G M L≤max ((degree T.a-1)*(M.card+L.card-2*(degree T.a-1))+
    (degree T.a-1)*(degree T.a-1)) ((degree T.a-1)*(M.card+L.card)+L.card-
    (degree T.a-1)*(degree T.a-1+1)) at ordinary
  rw [←sizes,tri] at ordinary
  change directed G M L≤max 104 (120+L.card-20) at ordinary
  rw [show 120+L.card-20=100+L.card by omega] at ordinary
  have product : directed G M L≤M.card*L.card := by
    rw [directed_rows]
    have each (z : Fin n) (_ : z∈M) : (row G L z).card≤L.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have sum := Finset.sum_le_sum each
    rwa [Finset.sum_const,Nat.nsmul_eq_mul] at sum
  let basicCut := min (M.card*L.card) (max 104 (100+L.card))
  let cut := if q=2 then min basicCut (max 1 E.card*L.card)
    else if q=4 ∧ E.card=0 then min basicCut (M.card+2*L.card) else basicCut
  have cutCap : directed G M L≤cut := by
    have standard : directed G M L≤basicCut := le_min product ordinary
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
  have split := (liveEdgeSplit%) G M L mL
  rw [cover] at split
  have combined := split.le.trans (Nat.add_le_add (Nat.add_le_add mCap lCap) cutCap)
  have density : G.edgeCountIn W.toList≤
      if (budget i).chorded then cap (30-H.card)+(30-H.card) else allowance H.card Z.card := by
    split
    · rename_i chorded
      obtain ⟨P⟩ := withChord chorded
      let B := W\H
      have hW : H⊆W := hSub.trans lSub
      have bSize : B.card=30-H.card := (Finset.card_sdiff_of_subset hW).trans (congrArg (·-H.card) wSize)
      have dis : Disjoint H B := Finset.disjoint_left.mpr (fun _ h b=>(Finset.mem_sdiff.mp b).2 h)
      have unite : H∪B=W := Finset.union_sdiff_of_subset hW
      have cut : directed G H B≤B.card := by
        rw [symmetric G H B,directed_rows]
        have once (z : Fin n) (hz : z∈B) : (row G H z).card≤1 := by
          apply Finset.card_le_one.mpr
          intro x hx y hy
          by_contra ne
          obtain ⟨xH,zx⟩ := Finset.mem_filter.mp hx
          obtain ⟨yH,zy⟩ := Finset.mem_filter.mp hy
          let path := (priorTuran% C13SixMarkedReturnDebits Erdos556External.C13SixMarkedReturnDebits.pathTwo)
            W (hW xH) (Finset.sdiff_subset hz) (hW yH) ne ((relation G).symmetric zx) zy
          exact C13Order47TriangleThirteenChordLights.noTwo v tri P avoid (hSub xH) (hSub yH)
            (Finset.mem_filter.mp xH).2 (Finset.mem_filter.mp yH).2 path
        have sum := Finset.sum_le_sum once
        rwa [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at sum
      have pieces := (liveEdgeSplit%) G H B dis
      rw [unite,stable H (fun _ h=>h),Nat.zero_add] at pieces
      rw [←bSize,pieces]
      exact Nat.add_le_add (paid G B (by omega) avoid) cut
    exact C13Order47TriangleThirteenIncidence.charge v width avoid
  have bill : G.edgeCountIn W.toList≤exteriorBound (budget i) M.card E.card H.card Z.card := by
    dsimp only [exteriorBound]
    rw [show 30-M.card=L.card by omega,show L.card-H.card=R.card by omega]
    apply le_min capW
    apply le_min ?_ density
    exact combined.trans_eq (by dsimp only [cut,basicCut,q];ac_rfl)
  have localFee (z : Fin n) (hz : z∈H) : f z≤5+(if z∈Z then 1 else 0) := by
    by_cases inZ : z∈Z
    · simpa [inZ,f,show C13Order44CrownModel.cap 2=6 by decide] using
        C13Order44CrownPaid.row_le v (lSub (hSub hz)) avoid
    · simp [inZ]
      by_contra! too
      exact inZ (Finset.mem_filter.mpr ⟨hz,too⟩)
  have tall := Finset.sum_le_sum localFee
  have zEq : H.filter (·∈Z)=Z := by
    ext z
    exact ⟨fun hz=>(Finset.mem_filter.mp hz).2,fun hz=>Finset.mem_filter.mpr ⟨zSub hz,hz⟩⟩
  rw [Finset.sum_add_distrib,←Finset.sum_filter,zEq] at tall
  have low := Finset.sum_le_sum (s:=R) (fun z hz=>(show f z≤4 by
    by_contra! too
    obtain ⟨inL,notHigh⟩ := Finset.mem_sdiff.mp hz
    exact notHigh (Finset.mem_filter.mpr ⟨inL,too⟩)))
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at tall low
  have total := Finset.sum_union (f:=f) mL
  rw [cover] at total
  have lightFee := Finset.sum_union (f:=f) hR
  rw [hCover] at lightFee
  have fitH := Finset.card_le_card hSub
  have fitZ := Finset.card_le_card zSub
  let m : Fin 31 := ⟨M.card,by omega⟩
  let u : Fin (m.val+1) := ⟨E.card,by change E.card<M.card+1;exact Nat.lt_succ_of_le eSize⟩
  let h : Fin (31-m.val) := ⟨H.card,by change H.card<31-M.card;omega⟩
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
  have numbers := strict m i u h z only
  change score (budget i) M.card E.card H.card Z.card<389 at numbers
  unfold score at numbers
  have count : 4*(30-M.card)+H.card+Z.card=4*R.card+5*H.card+Z.card := by omega
  clear * - cash bill total lightFee tall low endPay tailPay splitU numbers count dense
  omega

private theorem denseCase {n : Nat} {G : Graph n} (T : Triangular G) (tri : T.a=0)
    (length : T.route.length=13) (width : (exterior T).card=30)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount)
    (high : 212≤G.edgeCountIn (exterior T).toList) : False := by
  classical
  let W := exterior T
  let v : ModeOf T 2 := ⟨length.symm,by rw [tri];decide⟩
  let f (z : Fin n) := (support v z).length
  have noSix : ¬∃ F : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (F i) (F j)=true := by
    have no := T.maximal
    rw [show clique T.a=3 by rw [tri];decide] at no
    rintro ⟨F,edges⟩
    let cast : Fin 4 ↪ Fin 6 := ⟨Fin.castLE (by decide),Fin.castLE_injective _⟩
    exact no ⟨cast.trans F,fun i j ne=>edges _ _ (fun eq=>ne (cast.injective eq))⟩
  obtain ⟨D⟩ := C13Order45Dense30.recruit G W width avoid noSix high
  have ledger := (priorTuran% C13Order44CrownLedger Erdos556External.C13Order44CrownLedger.coreLedger)
    T v 2 length.symm avoid
  rw [show C13SmallCliqueDenseRows.fixed T.a 2=48 by rw [tri];decide] at ledger
  have fees := C13Order46ThreeContactBudget.paid D f
    (fun z hz=>(C13Order44CrownPaid.row_le v hz avoid : f z≤6))
    (C13Order46TriangleThirteenShore.incompatible v avoid D.apart (by rw [D.cover]) D.cleanA D.balanceB)
    (C13Order46TriangleThirteenShore.incompatible v avoid D.apart.symm
      (by rw [Finset.union_comm,D.cover]) D.cleanB D.balanceA)
  have dirt := C13Order44CleanFee.dirtyCap D
  have sizes := Finset.card_union_of_disjoint D.apart
  rw [D.cover,width] at sizes
  have table : ∀ a : Fin 31,a.val*(30-a.val)≤225 := by decide +kernel
  have product := table ⟨D.A.card,by omega⟩
  change D.A.card*(30-D.A.card)≤225 at product
  rw [show 30-D.A.card=D.B.card by omega] at product
  have edges := D.product
  change G.edgeCount≤48+G.edgeCountIn W.toList+(∑ z∈W,f z) at ledger
  change W.card=30 at width
  rw [width] at fees
  change 212≤G.edgeCountIn W.toList at high
  omega

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (tri : T.a=0)
    (length : T.route.length=13) (width : (exterior T).card=30)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount) : False := by
  by_cases high : 212≤G.edgeCountIn (exterior T).toList
  · exact denseCase T tri length width avoid dense high
  have exteriorCap : G.edgeCountIn (exterior T).toList≤211 := by omega
  have tag : threshold T.a=9 := by rw [tri];decide
  have anchors : directed G (pathSet T) (cliqueSet T.vertices)≤18 := by
    have raw := C13SmallCliqueShortContactCap.paid T avoid
    rw [show C13SmallCliqueShortContactCap.cap T.a T.route.length=18 by rw [length,tri];decide] at raw
    exact raw
  rcases C13Order45MaxChord.recruit T with empty|hit
  · obtain ⟨i,flag,basic,mark,endpoint⟩ := C13Order47TriangleThirteenContacts.actual T tri length avoid
      64 (.inl rfl) none rfl anchors
    have line : G.edgeCountIn (pathSet T).toList≤13+chordBudget 64 := by
      simpa only [length,show chordBudget 64=0 by decide,Nat.add_zero] using
        C13Order45MaxChord.straight T empty
    exact sparseCase T tri length width avoid dense exteriorCap i _ line basic mark endpoint
      (by intro yes; rw [flag] at yes; contradiction)
  obtain ⟨P⟩ := hit
  have codeFit : P.code<64 := Finset.mem_range.mp (Finset.mem_filter.mp P.exists_edge).1
  have bounded := C13Order45MaxChord.small P
  rw [tag] at bounded
  let c : Fin 65 := ⟨P.code,by omega⟩
  have narrow : G.edgeCountIn (pathSet T).toList≤
      13+(C13Order45MaxChord.candidates 9 13 P.code).length := by
    have estimate := C13Order45MaxChord.paid P
    rw [length,tag] at estimate
    exact estimate.trans (Nat.add_le_add_left (List.toFinset_card_le _) _)
  have broad := C13SmallCliqueTightChords.paid T 2 length.symm
  rw [length,tri] at broad
  have tight : G.edgeCountIn (pathSet T).toList≤13+chordBudget P.code := by
    unfold chordBudget
    rw [ite_eq_right (by omega),←Nat.add_min_add_left]
    exact le_min broad narrow
  have pairing : (some (C13Order45MaxChord.actual P) : Option (C13Order45AnchorProfile.Chord T)).map
      (fun x=>(x.a.val,x.b.val))=address P.code := by
    unfold address
    rw [ite_eq_right (by omega)]
    dsimp
    rw [C13Order45MaxChord.actualLeft P,C13Order45MaxChord.actualRight P,length]
  obtain ⟨i,flag,basic,mark,endpoint⟩ := C13Order47TriangleThirteenContacts.actual T tri length avoid
    c (.inr bounded) (some (C13Order45MaxChord.actual P)) pairing anchors
  exact sparseCase T tri length width avoid dense exteriorCap i _ tight basic mark endpoint (fun _=>⟨P⟩)

#print axioms excludes
end Erdos556External.C13Order47TriangleThirteen
