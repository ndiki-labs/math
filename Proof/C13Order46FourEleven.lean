module
import all C13Order46FourElevenIncidence
import all C13Order46FourElevenAnchors
import all C13Order46FourElevenDenseBudget
import all C13Order45Dense30

/-! Christian Hissibini, private. Exclude the final eleven-edge return
to a four-clique in the actual dense block of order 46. -/
namespace Erdos556External.C13Order46FourEleven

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
open C13SmallCliqueExteriorCaps (cap paid)
private def chordFee (c : Nat) : Nat :=
  if c=64 then 0 else min (C13SmallCliqueTightChords.cap 1 0)
    (C13Order45MaxChord.candidates 8 11 c).length

private def endFee (b : Option (Nat × Nat)) : Nat :=
  min 5 (3+count 8 11 3 b)

private theorem profiles : ∀ c : Fin 65, admissibleCode c.val →
    (17+chordFee c.val+C13Order46FourElevenAnchors.cap c.val≤48 ∧ endFee (shape c.val)≤3) ∨
    (17+chordFee c.val+C13Order46FourElevenAnchors.cap c.val≤38 ∧ endFee (shape c.val)≤5) := by
  decide +kernel

private def insideHigh (h z : Nat) : Nat :=
  min (cap h) (min (3*(h-z)/2) (SimpleGraph.turanNumber (h-z) 4))

private def exteriorBound (m u h z : Nat) : Nat :=
  let l := 30-m
  let r := l-h
  let y := 30-h
  let eH := insideHigh h z
  let eR := min (cap r) (SimpleGraph.turanNumber r 4)
  let left := min (cap m) (min (7*m/2) (min (SimpleGraph.turanNumber m 4)
    ((m-u)+u*(m-u)+(RamseyC9.edgePairs u).length)))
  let right := min (cap l) (min (SimpleGraph.turanNumber l 4)
    (eH+eR+min (h+2*r) (h*r)))
  let cut := min (m*l) (max 81 (78+l))
  min 211 (min (cap (30-z)+y) (min (cap y+eH+h+2*y) (left+right+cut)))

private def score (g fee m u h z : Nat) : Nat :=
  g+exteriorBound m u h z+5*(m-u)+fee*u+3*(30-m-h)+4*h+2*z

private theorem checkedRow (m : Fin 31) :
    ∀ (u : Fin (m.val+1)) (h : Fin (31-m.val)) (z : Fin (h.val+1)),
    score 48 3 m.val u.val h.val z.val<386 ∧
    score 38 5 m.val u.val h.val z.val<386 := by
  fin_cases m <;> simp only [score,exteriorBound,insideHigh,SimpleGraph.turanNumber_eq] <;> decide +kernel

private noncomputable def sixSide {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 2) :=
  (high v).filter (fun z=>5≤(support v z).length)

private theorem sparseCase {n : Nat} {G : Graph n} (T : Triangular G) (four : T.a=1)
    (length : T.route.length=11) (width : (exterior T).card=30)
    (avoid : ¬G.ContainsCycle 13) (dense : 386≤G.edgeCount)
    (capW : G.edgeCountIn (exterior T).toList≤211)
    (C : Option (C13Order45AnchorProfile.Chord T)) {b : Option (Nat × Nat)} (chord : Nat)
    (identified : C.map (fun c=>(c.a.val,c.b.val))=b)
    (pathCap : G.edgeCountIn (pathSet T).toList≤11+chord)
    (anchorFee : Nat) (anchors : directed G (pathSet T) (cliqueSet T.vertices)≤anchorFee)
    (profile : (17+chord+anchorFee≤48 ∧ endFee b≤3) ∨
      (17+chord+anchorFee≤38 ∧ endFee b≤5)) : False := by
  classical
  let W := exterior T
  let M := marked T
  let L := light T
  let q := (3 : Nat)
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
  have wSize : W.card=30 := width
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
  have e3 : q=3 := rfl
  have onEnd (z : Fin n) (hz : z∈E) : f z≤endFee b := by
    have mk := eSub hz
    have cs := C13Order45MarkedSlotFee.endpoint T C hz
    rw [identified,length,show threshold T.a=8 by rw [four];decide,e3] at cs
    have anchorsZ :=
      (priorTuran% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
        G T.vertices T.complete T.maximal
        ((priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) (mSub mk))
    have aux : clique T.a-1=3 := congrArg (fun i : Nat=>i-1) ck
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
    have live := paid G H (by omega) avoid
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
  have sSize : S.card=30-Z.card := by
    rw [show S.card=W.card-Z.card from Finset.card_sdiff_of_subset zW,wSize]
  have w₀Size : W₀.card=30-H.card := by
    rw [show W₀.card=W.card-H.card from Finset.card_sdiff_of_subset hW,wSize]
  have eSplit := (liveEdgeSplit%) G Z S zS
  rw [zCover,emptyZ,Nat.zero_add] at eSplit
  have fromZ : G.edgeCountIn W.toList≤cap (30-Z.card)+(30-H.card) := by
    rw [←sSize,←w₀Size,eSplit]
    apply Nat.add_le_add (paid G S (by omega) avoid)
    have parts : directed G Z S=directed G Z Y+directed G Z W₀ := by
      rw [←coverS,symmetric G Z (Y∪W₀),directed_rows,
        Finset.sum_union (dis₀.mono ySub (fun _ h=>h)),←directed_rows,←directed_rows,
        symmetric G Y Z,symmetric G W₀ Z]
    rw [parts,isolate Y ySub,Nat.zero_add]
    exact cutZ W₀ Finset.sdiff_subset
  have hCut (B : Finset (Fin n)) (dis : Disjoint H B) (fits : B⊆W) :
      directed G H B≤H.card+2*B.card :=
    C13Order46FourElevenIncidence.cut v avoid H B dis (fun _ h=>h) fits
  have fromH : G.edgeCountIn W.toList≤cap (30-H.card)+insideHigh H.card Z.card+H.card+2*(30-H.card) := by
    have split := (liveEdgeSplit%) G H W₀ dis₀
    rw [cover₀] at split
    have raw := paid G W₀ (by omega) avoid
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
  have smallR := le_min (paid G R (by omega) avoid) (turan R)
  have cutFinal := le_min (hCut R hR (Finset.sdiff_subset.trans lSub)) cutHL
  have lowL := lSplit.le.trans (Nat.add_le_add (Nat.add_le_add eH smallR) cutFinal)
  have lCap := le_min (paid G L (by omega) avoid) (le_min (turan L) lowL)
  have free : C13SmallCliqueMarkedPathBound.Free G M 8 := by
    rintro x y ⟨Q⟩
    exact C13Order45ReturnCounts.noMarkedReturn T avoid (by rw [four];decide) (by decide)
      (head_mem Q) (tail_mem Q) ⟨⟨Q.path,fun i=>mSub (Q.contained i)⟩⟩
  have edgeM := C13SmallCliqueMarkedPathBound.paid G M (by decide : 1≤8) free
  have reached := C13Order45ReturnCounts.markedBound G W M mSub q (by decide)
  change G.edgeCountIn M.toList≤2*(M.card-E.card)/2+E.card*(M.card-E.card)+
    (RamseyC9.edgePairs E.card).length at reached
  have simplifyMiddle : 2*(M.card-E.card)/2=M.card-E.card := by omega
  rw [simplifyMiddle] at reached
  have mCap := le_min (paid G M (by omega) avoid)
    (le_min (show G.edgeCountIn M.toList≤7*M.card/2 from by omega) (le_min (turan M) reached))
  have ordinary := C13Order45CutBound.actual T avoid (by rw [four];change 6≤M.card+L.card;omega)
  change directed G M L≤max ((degree T.a-1)*(M.card+L.card-2*(degree T.a-1))+
    (degree T.a-1)*(degree T.a-1)) ((degree T.a-1)*(M.card+L.card)+L.card-
    (degree T.a-1)*(degree T.a-1+1)) at ordinary
  rw [←sizes,four] at ordinary
  change directed G M L≤max 81 (90+L.card-12) at ordinary
  rw [show 90+L.card-12=78+L.card by omega] at ordinary
  have product : directed G M L≤M.card*L.card := by
    rw [directed_rows]
    have each (z : Fin n) (_ : z∈M) : (row G L z).card≤L.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have sum := Finset.sum_le_sum each
    rwa [Finset.sum_const,Nat.nsmul_eq_mul] at sum
  have cutCap := le_min product ordinary
  have split := (liveEdgeSplit%) G M L mL
  rw [cover] at split
  have combined := split.le.trans (Nat.add_le_add (Nat.add_le_add mCap lCap) cutCap)
  have bill := le_min capW (le_min fromZ (le_min fromH combined))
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
  have numbers := checkedRow m u h z
  change score 48 3 M.card E.card H.card Z.card<386 ∧ score 38 5 M.card E.card H.card Z.card<386 at numbers
  have rawbill : G.edgeCountIn W.toList≤exteriorBound M.card E.card H.card Z.card := by
    dsimp only [exteriorBound]
    rw [show 30-M.card=L.card by omega,show L.card-H.card=R.card by omega]
    exact bill
  have contrad {g k : Nat} (first : 17+chord+anchorFee≤g) (second : endFee b≤k)
      (fail : score g k M.card E.card H.card Z.card<386) : False := by
    have monotone := Nat.mul_le_mul_right E.card second
    unfold score at fail
    rw [show 30-M.card-H.card=R.card by omega] at fail
    omega
  rcases profile with prep|prep
  · exact contrad prep.1 prep.2 numbers.1
  exact contrad prep.1 prep.2 numbers.2

private theorem denseCase {n : Nat} {G : Graph n} (T : Triangular G) (four : T.a=1)
    (length : T.route.length=11) (width : (exterior T).card=30)
    (avoid : ¬G.ContainsCycle 13) (dense : 386≤G.edgeCount)
    (high : 212≤G.edgeCountIn (exterior T).toList) : False := by
  classical
  let W := exterior T
  let v : ModeOf T 2 := ⟨length.symm,by rw [four];decide⟩
  let f (z : Fin n) := (support v z).length
  have noSix : ¬∃ F : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (F i) (F j)=true := by
    have no := T.maximal
    rw [show clique T.a=4 by rw [four];decide] at no
    rintro ⟨F,edges⟩
    let cast : Fin 5 ↪ Fin 6 := ⟨Fin.castLE (by decide),Fin.castLE_injective _⟩
    exact no ⟨cast.trans F,fun i j ne=>edges _ _ (fun eq=>ne (cast.injective eq))⟩
  obtain ⟨D⟩ := C13Order45Dense30.recruit G W width avoid noSix high
  have ledger := (priorTuran% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.exterior_pay)
    T 0 length.symm avoid v
  rw [show C13SmallCliqueDenseRows.fixed T.a 0=49 by rw [four];decide] at ledger
  have fees := C13Order46FourElevenDenseBudget.paid D f
    (fun z hz=>(C13Order43MotifPaid.row_le v hz avoid : f z≤6))
    (C13Order46FourElevenTernaryShore.incompatible v avoid D.apart (by rw [D.cover]) D.cleanA D.balanceB)
    (C13Order46FourElevenTernaryShore.incompatible v avoid D.apart.symm
      (by rw [Finset.union_comm,D.cover]) D.cleanB D.balanceA)
  have dirt := C13Order44CleanFee.dirtyCap D
  have sizes := Finset.card_union_of_disjoint D.apart
  rw [D.cover,width] at sizes
  have table : ∀ a : Fin 31,a.val*(30-a.val)≤225 := by decide +kernel
  have product := table ⟨D.A.card,by omega⟩
  change D.A.card*(30-D.A.card)≤225 at product
  rw [show 30-D.A.card=D.B.card by omega] at product
  have edges := D.product
  change G.edgeCount≤49+G.edgeCountIn W.toList+(∑ z∈W,f z) at ledger
  change W.card=30 at width
  rw [width] at fees
  change 212≤G.edgeCountIn W.toList at high
  omega

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (four : T.a=1)
    (length : T.route.length=11) (width : (exterior T).card=30)
    (avoid : ¬G.ContainsCycle 13) (dense : 386≤G.edgeCount) : False := by
  by_cases rich : 212≤G.edgeCountIn (exterior T).toList
  · exact denseCase T four length width avoid dense rich
  have sparse : G.edgeCountIn (exterior T).toList≤211 := by omega
  rcases C13Order45MaxChord.recruit T with empty|hit
  · have pair : Option.map (fun x : C13Order45AnchorProfile.Chord T=>(x.a.val,x.b.val)) none=shape 64 := rfl
    have valid : admissibleCode 64 := by decide
    have anchors := C13Order46FourElevenAnchors.paid four length none 64 valid pair
    exact sparseCase T four length width avoid dense sparse none (b:=shape 64) (chordFee 64) pair
      (by simpa only [length,show chordFee 64=0 by decide,Nat.add_zero] using
        C13Order45MaxChord.straight T empty)
      _ anchors (profiles 64 valid)
  obtain ⟨P⟩ := hit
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
    rw [ite_eq_right (by omega),←Nat.add_min_add_left]
    exact le_min broad narrow
  have pairing : (some (C13Order45MaxChord.actual P) : Option (C13Order45AnchorProfile.Chord T)).map
      (fun x=>(x.a.val,x.b.val))=shape P.code := by
    unfold shape
    rw [ite_eq_right (by omega)]
    dsimp
    rw [C13Order45MaxChord.actualLeft P,C13Order45MaxChord.actualRight P,length]
  exact sparseCase T four length width avoid dense sparse (some (C13Order45MaxChord.actual P)) _
    pairing tight _ (C13Order46FourElevenAnchors.paid four length _ _ valid pairing)
    (profiles ⟨P.code,by omega⟩ valid)

#print axioms excludes
end Erdos556External.C13Order46FourEleven
