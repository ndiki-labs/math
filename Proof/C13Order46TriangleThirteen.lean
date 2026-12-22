module
import all C13Order46TriangleFourteen
import all C13Order46TriangleThirteenIncidence
import all C13Order46ThreeContactBudget

/-! Christian Hissibini, private. The thirteen-edge triangular return:
charge the four-edge marked endpoints and the high light incidences. -/
namespace Erdos556External.C13Order46TriangleThirteen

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
open C13Order46TriangleThirteenIncidence (high six allowance)
open C13SmallCliqueExteriorCaps (cap paid)
private def shape (c : Nat) : Nat × Nat := (c/8,13-c%8)

private def chordFee (c : Nat) : Nat :=
  min (C13SmallCliqueTightChords.cap 0 2) (C13Order45MaxChord.candidates 9 13 c).length

private def endFee (b : Option (Nat × Nat)) : Nat :=
  min 5 (2+count 9 13 4 b)

private theorem profiles : ∀ c : Fin 64, C13Order45MaxChord.skip c.val≤7 →
    (34+chordFee c.val≤48 ∧ endFee (some (shape c.val))≤2) ∨
    (34+chordFee c.val≤40 ∧ endFee (some (shape c.val))≤5) ∨
    (34+chordFee c.val≤42 ∧ endFee (some (shape c.val))≤4) := by decide +kernel

private def exteriorBound (m u h z : Nat) : Nat :=
  let l := 29-m
  let r := l-h
  let left := min (cap m) (min (4*m) (min (SimpleGraph.turanNumber m 3)
    (3*(m-u)/2+u*(m-u)+(RamseyC9.edgePairs u).length)))
  let right := min (cap l) (min (SimpleGraph.turanNumber l 3) (SimpleGraph.turanNumber r 3+h*r))
  let ordinary := min (m*l) (max 100 (96+l))
  let cut := if u=0 then min ordinary (m+2*l) else ordinary
  min 197 (min (SimpleGraph.turanNumber (29-z) 3+(29-z)) (min (allowance h z) (left+right+cut)))

private def score (g fee m u h z : Nat) : Nat :=
  g+exteriorBound m u h z+5*(m-u)+fee*u+4*(29-m-h)+5*h+z

private theorem checkedRow (m : Fin 30) :
    ∀ (u : Fin (m.val+1)) (h : Fin (30-m.val)) (z : Fin (h.val+1)),
    score 48 2 m.val u.val h.val z.val<386 ∧
    score 40 5 m.val u.val h.val z.val<386 ∧
    score 42 4 m.val u.val h.val z.val<386 := by
  fin_cases m <;> simp only [score,exteriorBound,SimpleGraph.turanNumber_eq] <;> decide +kernel

private theorem sparseCase {n : Nat} {G : Graph n} (T : Triangular G) (tri : T.a=0)
    (length : T.route.length=13) (width : (exterior T).card=29)
    (avoid : ¬G.ContainsCycle 13) (dense : 386≤G.edgeCount)
    (capW : G.edgeCountIn (exterior T).toList≤197)
    (C : Option (C13Order45AnchorProfile.Chord T)) {b : Option (Nat × Nat)} (chord : Nat)
    (identified : C.map (fun c=>(c.a.val,c.b.val))=b)
    (pathCap : G.edgeCountIn (pathSet T).toList≤13+chord)
    (anchors : directed G (pathSet T) (cliqueSet T.vertices)≤18)
    (profile : (34+chord≤48 ∧ endFee b≤2) ∨
      (34+chord≤40 ∧ endFee b≤5) ∨ (34+chord≤42 ∧ endFee b≤4)) : False := by
  classical
  let W := exterior T
  let M := marked T
  let L := light T
  let q := (4 : Nat)
  let E := endpoints G W M q
  let K := cliqueSet T.vertices
  let P := pathSet T
  let v : ModeOf T 2 := ⟨length.symm,by rw [tri];decide⟩
  let f (z : Fin n) := (support v z).length
  let H := high v
  let Z := six v
  let R := L\H
  let S := W\Z
  have wSize : W.card=29 := width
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
  change directed G P K≤18 at anchors
  rw [cuts] at ledger
  change G.edgeCountIn P.toList≤13+chord at pathCap
  have cash : G.edgeCount≤34+chord+G.edgeCountIn W.toList+(∑ z∈W,f z) := by omega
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
    C13Order45TriangleThirteenMotif.markFee v hz avoid
  have e4 : q=4 := rfl
  have onEnd (z : Fin n) (hz : z∈E) : f z≤endFee b := by
    have mk := eSub hz
    have cs := C13Order45MarkedSlotFee.endpoint T C hz
    rw [identified,length,show threshold T.a=9 by rw [tri];decide,e4] at cs
    have anchorsZ :=
      (priorTuran% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
        G T.vertices T.complete T.maximal
        ((priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) (mSub mk))
    have aux : clique T.a-1=2 := congrArg (fun i : Nat=>i-1) ck
    rw [aux] at anchorsZ
    unfold endFee
    exact le_min (onMark z mk) (by rw [fEq];omega)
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
  have sSize : S.card=29-Z.card := by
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
  have cutZ : directed G Z S≤S.card := by
    rw [symmetric G Z S,directed_rows]
    have once (u : Fin n) (hu : u∈S) : (row G Z u).card≤1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      by_contra ne
      obtain ⟨inX,edgeX⟩ := Finset.mem_filter.mp hx
      obtain ⟨inY,edgeY⟩ := Finset.mem_filter.mp hy
      obtain ⟨_,fx⟩ := Finset.mem_filter.mp inX
      obtain ⟨_,fy⟩ := Finset.mem_filter.mp inY
      let P := (priorTuran% C13SixMarkedReturnDebits Erdos556External.C13SixMarkedReturnDebits.pathTwo)
        W (zW inX) (Finset.sdiff_subset hu) (zW inY) ne ((relation G).symmetric edgeX) edgeY
      exact C13Order46TriangleThirteenIncidence.noTwo v avoid
        (hSub (zSub inX)) (hSub (zSub inY)) fx (by omega) P
    have total := Finset.sum_le_sum once
    rwa [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at total
  have eSplit := (liveEdgeSplit%) G Z S zS
  rw [zCover,stable Z zSub,Nat.zero_add] at eSplit
  have fromZ : G.edgeCountIn W.toList≤SimpleGraph.turanNumber (29-Z.card) 3+(29-Z.card) := by
    rw [←sSize,eSplit]
    exact Nat.add_le_add (turan S) cutZ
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
      (head_mem Q) (tail_mem Q) ⟨⟨Q.path,fun i=>mSub (Q.contained i)⟩⟩
  have edgeM := C13SmallCliqueMarkedPathBound.paid G M (by decide : 1≤9) free
  have reached := C13Order45ReturnCounts.markedBound G W M mSub q (by decide)
  change G.edgeCountIn M.toList≤3*(M.card-E.card)/2+E.card*(M.card-E.card)+
    (RamseyC9.edgePairs E.card).length at reached
  have mCap := le_min (paid G M (by omega) avoid)
    (le_min (show G.edgeCountIn M.toList≤4*M.card from by omega) (le_min (turan M) reached))
  have ordinary := C13Order45CutBound.actual T avoid (by rw [tri];change 8≤M.card+L.card;omega)
  change directed G M L≤max ((degree T.a-1)*(M.card+L.card-2*(degree T.a-1))+
    (degree T.a-1)*(degree T.a-1)) ((degree T.a-1)*(M.card+L.card)+L.card-
    (degree T.a-1)*(degree T.a-1+1)) at ordinary
  rw [←sizes,tri] at ordinary
  change directed G M L≤max 100 (116+L.card-20) at ordinary
  rw [show 116+L.card-20=96+L.card by omega] at ordinary
  have product : directed G M L≤M.card*L.card := by
    rw [directed_rows]
    have each (z : Fin n) (_ : z∈M) : (row G L z).card≤L.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have sum := Finset.sum_le_sum each
    rwa [Finset.sum_const,Nat.nsmul_eq_mul] at sum
  let cut := if E.card=0 then min (min (M.card*L.card) (max 100 (96+L.card))) (M.card+2*L.card)
    else min (M.card*L.card) (max 100 (96+L.card))
  have cutCap : directed G M L≤cut := by
    have standard := le_min product ordinary
    unfold cut
    split
    · rename_i zero
      have none (x : Fin n) (hx : x∈M) (y : Fin n) (hy : y∈M) :
          ¬Nonempty (On (C12ShortCircumference.relation G) 4 x y (↑(M∪L) : Set (Fin n))) := by
        rintro ⟨P⟩
        rw [cover] at P
        have found : x∈E := Finset.mem_filter.mpr ⟨hx,y,hy,⟨P⟩⟩
        rw [Finset.card_eq_zero.mp zero] at found
        exact Finset.notMem_empty _ found
      exact le_min standard (C13ExteriorFourPathBound.cuts G M L mL none).2
    exact standard
  have split := (liveEdgeSplit%) G M L mL
  rw [cover] at split
  have combined := split.le.trans (Nat.add_le_add (Nat.add_le_add mCap lCap) cutCap)
  have charge := C13Order46TriangleThirteenIncidence.charge v width avoid
  have bill := le_min capW (le_min fromZ (le_min charge combined))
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
  let m : Fin 30 := ⟨M.card,by omega⟩
  let u : Fin (m.val+1) := ⟨E.card,by change E.card<M.card+1;exact Nat.lt_succ_of_le eSize⟩
  let h : Fin (30-m.val) := ⟨H.card,by change H.card<30-M.card;omega⟩
  let z : Fin (h.val+1) := ⟨Z.card,by change Z.card<H.card+1;exact Nat.lt_succ_of_le fitZ⟩
  have numbers := checkedRow m u h z
  change score 48 2 M.card E.card H.card Z.card<386 ∧ score 40 5 M.card E.card H.card Z.card<386 ∧
    score 42 4 M.card E.card H.card Z.card<386 at numbers
  have rawbill : G.edgeCountIn W.toList≤exteriorBound M.card E.card H.card Z.card := by
    dsimp only [exteriorBound]
    rw [show 29-M.card=L.card by omega,show L.card-H.card=R.card by omega]
    exact bill
  have contrad {g k : Nat} (first : 34+chord≤g) (second : endFee b≤k)
      (fail : score g k M.card E.card H.card Z.card<386) : False := by
    have monotone := Nat.mul_le_mul_right E.card second
    unfold score at fail
    rw [show 29-M.card-H.card=R.card by omega] at fail
    omega
  rcases profile with prep|prep|prep
  · exact contrad prep.1 prep.2 numbers.1
  · exact contrad prep.1 prep.2 numbers.2.1
  exact contrad prep.1 prep.2 numbers.2.2

private theorem denseCase {n : Nat} {G : Graph n} (T : Triangular G) (tri : T.a=0)
    (length : T.route.length=13) (width : (exterior T).card=29)
    (avoid : ¬G.ContainsCycle 13) (dense : 386≤G.edgeCount)
    (high : 198≤G.edgeCountIn (exterior T).toList) : False := by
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
  obtain ⟨D⟩ := (priorTuran% C13Order45Dense29 Erdos556External.C13Order45Dense29.recruit) G W width avoid noSix high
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
  have table : ∀ a : Fin 30,a.val*(29-a.val)≤210 := by decide +kernel
  have product := table ⟨D.A.card,by omega⟩
  change D.A.card*(29-D.A.card)≤210 at product
  rw [show 29-D.A.card=D.B.card by omega] at product
  have edges := D.product
  change G.edgeCount≤48+G.edgeCountIn W.toList+(∑ z∈W,f z) at ledger
  change W.card=29 at width
  rw [width] at fees
  change 198≤G.edgeCountIn W.toList at high
  omega

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (tri : T.a=0)
    (length : T.route.length=13) (width : (exterior T).card=29)
    (avoid : ¬G.ContainsCycle 13) (dense : 386≤G.edgeCount) : False := by
  by_cases rich : 198≤G.edgeCountIn (exterior T).toList
  · exact denseCase T tri length width avoid dense rich
  have sparse : G.edgeCountIn (exterior T).toList≤197 := by omega
  have anchors := C13SmallCliqueShortContactCap.paid T avoid
  rw [show C13SmallCliqueShortContactCap.cap T.a T.route.length=18 by rw [length,tri];decide] at anchors
  rcases C13Order45MaxChord.recruit T with empty|hit
  · exact sparseCase T tri length width avoid dense sparse none (b:=none) 0 rfl
      (by simpa only [length,Nat.add_zero] using C13Order45MaxChord.straight T empty)
      anchors (.inr (.inl ⟨by decide,by decide⟩))
  obtain ⟨P⟩ := hit
  have codeFit : P.code<64 := Finset.mem_range.mp (Finset.mem_filter.mp P.exists_edge).1
  have bounded := C13Order45MaxChord.small P
  rw [show threshold T.a=9 by rw [tri];decide] at bounded
  have narrow : G.edgeCountIn (pathSet T).toList≤
      13+(C13Order45MaxChord.candidates 9 13 P.code).length := by
    have estimate := C13Order45MaxChord.paid P
    rw [length,show threshold T.a=9 by rw [tri];decide] at estimate
    exact estimate.trans (Nat.add_le_add_left (List.toFinset_card_le _) _)
  have broad := C13SmallCliqueTightChords.paid T 2 length.symm
  rw [length,tri] at broad
  have tight : G.edgeCountIn (pathSet T).toList≤13+chordFee P.code := by
    unfold chordFee
    rw [←Nat.add_min_add_left]
    exact le_min broad narrow
  have pairing : (some (C13Order45MaxChord.actual P) : Option (C13Order45AnchorProfile.Chord T)).map
      (fun c=>(c.a.val,c.b.val))=some (shape P.code) := by
    dsimp [shape]
    rw [C13Order45MaxChord.actualLeft P,C13Order45MaxChord.actualRight P,length]
  exact sparseCase T tri length width avoid dense sparse (some (C13Order45MaxChord.actual P)) _
    pairing tight anchors (profiles ⟨P.code,codeFit⟩ bounded)

#print axioms excludes
end Erdos556External.C13Order46TriangleThirteen
