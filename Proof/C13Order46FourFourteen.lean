module
import all C13Order45MarkedSlotFee
import all C13Order45CutBound
import all C13Order45FourteenSlots
import all C13Order45TuranReturn
import all C13Order46AnchorsByEnds
import all C13Order44CleanFee

/-! Christian Hissibini, private. The three-edge marked returns charge
both the real marked subgraph and the available contacts of its rows. -/
namespace Erdos556External.C13Order46FourFourteen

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

private def shape (c : Nat) : Nat × Nat := (c/8,14-c%8)

private def ret (_ : Fin 3) : Nat := 4

private def fee (a : Fin 3) : Nat :=
  (RamseyC9.edgePairs (clique a)).length+14+21

def size (a : Fin 3) : Nat := 31-clique a

private def score (a : Fin 3) (b : Option (Nat × Nat)) (chords m h : Nat) : Nat :=
  let w := size a
  let r := clique a
  let t := threshold a
  let q := ret a
  let d := degree a-1
  let l := w-m
  let em := min ((t-1)*m/2) (min (SimpleGraph.turanNumber m r)
    ((q-1)*(m-h)/2+h*(m-h)+(RamseyC9.edgePairs h).length))
  let cut := min (m*l) (max (d*(w-2*d)+d*d) (d*w+l-d*(d+1)))
  fee a+chords+min 170 (em+cut+SimpleGraph.turanNumber l r)+
    (r-1+min 4 (count t 14 0 b))*(m-h)+
    (r-1+min (min 4 (count t 14 0 b)) (count t 14 q b))*h+5*l

private theorem straightCheck (a : Fin 3) (four : a=1) :
    ∀ m h : Fin (size a+1), h.val≤m.val → score a none 0 m.val h.val<386 := by
  subst a
  simp only [score,SimpleGraph.turanNumber_eq]
  decide +kernel

private def charge (a : Fin 3) (c : Nat) : Nat :=
  min (C13SmallCliqueTightChords.cap a 3) (C13Order45MaxChord.candidates (threshold a) 14 c).length

private theorem chordCheck (a : Fin 3) (four : a=1) :
    ∀ c : Fin 64, C13Order45MaxChord.skip c.val≤threshold a-2 →
      ∀ m h : Fin (size a+1), h.val≤m.val →
        score a (some (shape c.val)) (charge a c.val) m.val h.val<386 := by
  subst a
  simp only [score,SimpleGraph.turanNumber_eq]
  decide +kernel

private theorem case_of_cap {n : Nat} {G : Graph n} (T : Triangular G) (four : T.a=1)
    (length : T.route.length=14) (width : (exterior T).card=size T.a)
    (avoid : ¬G.ContainsCycle 13) (dense : 386≤G.edgeCount)
    (capW : G.edgeCountIn (exterior T).toList≤170)
    (C : Option (C13Order45AnchorProfile.Chord T)) {b : Option (Nat × Nat)} (chord : Nat)
    (identified : C.map (fun c=>(c.a.val,c.b.val))=b)
    (pathCap : G.edgeCountIn (pathSet T).toList≤14+chord)
    (check : ∀ m h : Fin (size T.a+1), h.val≤m.val → score T.a b chord m.val h.val<386) : False := by
  classical
  let W := exterior T
  let M := marked T
  let L := light T
  let q := ret T.a
  let E := endpoints G W M q
  let K := cliqueSet T.vertices
  let P := pathSet T
  let f (z : Fin n) := (row G K z).card+(row G P z).card
  have wSize : W.card=size T.a := width
  have wBound : size T.a≤34 := by rw [four];decide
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
  have anchors := C13Order46AnchorsByEnds.fifteen T four length
  change directed G P K≤21 at anchors
  rw [cuts] at ledger
  change G.edgeCountIn P.toList≤14+chord at pathCap
  have cash : G.edgeCount≤fee T.a+chord+G.edgeCountIn W.toList+(∑ z∈W,f z) := by
    unfold fee
    omega
  have fEq (z : Fin n) : f z=(attachments G T.vertices z).card+(slots T.route z).card := by
    unfold f P K
    rw [(priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.slotCount),
      (priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.anchorCount)]
  have brief : T.route.length≤22 := by omega
  have slotEq (k : Nat) :
      count (threshold T.a) T.route.length k (C.map (fun c=>(c.a.val,c.b.val)))=count (threshold T.a) 14 k b := by
    rw [identified,length]
  have anchorFee (z) (hz : z∈W) : (attachments G T.vertices z).card≤clique T.a-1 :=
    (priorTuran% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
      G T.vertices T.complete T.maximal
      ((priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) hz)
  have onMark (z : Fin n) (hz : z∈M) :
      f z≤clique T.a-1+min 4 (count (threshold T.a) 14 0 b) := by
    have s4 := C13SmallCliqueRowBounds.marked_row T brief hz
    have cs := C13Order45MarkedSlotFee.zero T C hz
    rw [fEq]
    exact Nat.add_le_add (anchorFee z (mSub hz)) (le_min s4 (cs.trans_eq (slotEq 0)))
  have onEnd (z : Fin n) (hz : z∈E) :
      f z≤clique T.a-1+min (min 4 (count (threshold T.a) 14 0 b)) (count (threshold T.a) 14 q b) := by
    have mk := eSub hz
    have cs := C13Order45MarkedSlotFee.endpoint T C hz
    have byPath := Nat.add_le_add (anchorFee z (mSub mk)) (cs.trans_eq (slotEq q))
    rw [←fEq] at byPath
    exact (le_min (onMark z mk) byPath).trans_eq (Nat.add_min_add_left _ _ _)
  have onLight (z : Fin n) (hz : z∈L) : f z≤5 := by
    have out := lSub hz
    have one : (attachments G T.vertices z).card≤1 := by
      by_contra! many
      exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨out,many⟩)
    rw [fEq]
    have lowSlots := C13Order45FourteenSlots.cap T (.inr four) length out avoid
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
  have limit : ∀ a : Fin 3,1≤threshold a ∧ threshold a≤10 ∧ 1≤ret a ∧
      2*(degree a-1)≤size a := by decide +kernel
  obtain ⟨first,last,qPos,cutRoom⟩ := limit T.a
  have free : C13SmallCliqueMarkedPathBound.Free G M (threshold T.a) := by
    rintro x y ⟨Q⟩
    exact C13Order45ReturnCounts.noMarkedReturn T avoid le_rfl last
      (head_mem Q) (tail_mem Q) ⟨⟨Q.path,fun i=>mSub (Q.contained i)⟩⟩
  have markEdges := C13SmallCliqueMarkedPathBound.paid G M first free
  have reachedEdges := C13Order45ReturnCounts.markedBound G W M mSub q qPos
  change G.edgeCountIn M.toList≤(q-1)*(M.card-E.card)/2+E.card*(M.card-E.card)+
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
  have bill : G.edgeCountIn W.toList≤
      min 170
        (min ((threshold T.a-1)*M.card/2) (min (SimpleGraph.turanNumber M.card (clique T.a))
          ((q-1)*(M.card-E.card)/2+E.card*(M.card-E.card)+(RamseyC9.edgePairs E.card).length))+
        min (M.card*L.card) (max (d*(size T.a-2*d)+d*d) (d*size T.a+L.card-d*(d+1)))+
        SimpleGraph.turanNumber L.card (clique T.a)) :=
    le_min capW (by omega)
  have numerical := check ⟨M.card,by omega⟩ ⟨E.card,by omega⟩ eSize
  change score T.a b chord M.card E.card<386 at numerical
  dsimp [score] at numerical
  rw [show size T.a-M.card=L.card by omega] at numerical
  dsimp [q,d] at bill
  dsimp [q] at endFee
  clear * - dense cash fee sums endFee tailFee lFee bill numerical
  omega

private theorem denseCase {n : Nat} {G : Graph n} (T : Triangular G) (four : T.a=1)
    (length : T.route.length=14) (width : (exterior T).card=27)
    (avoid : ¬G.ContainsCycle 13) (dense : 386≤G.edgeCount)
    (high : 171≤G.edgeCountIn (exterior T).toList) : False := by
  classical
  let W := exterior T
  let K := cliqueSet T.vertices
  let P := pathSet T
  have noSix : ¬∃ F : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (F i) (F j)=true := by
    have no := T.maximal
    rw [show clique T.a=4 by rw [four];decide] at no
    rintro ⟨F,edges⟩
    let cast : Fin 5 ↪ Fin 6 := ⟨Fin.castLE (by decide),Fin.castLE_injective _⟩
    exact no ⟨cast.trans F,fun i j ne=>edges _ _ (fun eq=>ne (cast.injective eq))⟩
  obtain ⟨D⟩ := C13Order44DenseCut.recruitEither G W width (.inl rfl) avoid noSix high
  have base := (priorTuran% C13SmallCliqueDenseRows Erdos556External.C13SmallCliqueDenseRows.baseCount)
    T 3 length.symm avoid
  have apart : Disjoint K P := Finset.disjoint_left.mpr (by
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
    exact T.route.route.exterior i ((C13CliqueNineShortBudget.in_clique T.vertices _).mp hx))
  have distributive : directed G W (K∪P)=directed G W K+directed G W P := by
    simp only [symmetric G W,directed_rows,Finset.sum_union apart]
  rw [←distributive,directed_rows] at base
  have rows (z : Fin n) (hz : z∈W) : (row G (K∪P) z).card≤7 := by
    have eq : (row G (K∪P) z).card=(row G K z).card+(row G P z).card := by
      have both : row G (K∪P) z=row G K z∪row G P z := by
        ext i
        simp only [row,Finset.mem_filter,Finset.mem_union]
        tauto
      have splitRows : Disjoint (row G K z) (row G P z) :=
        apart.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [both,Finset.card_union_of_disjoint splitRows]
    rw [eq]
    have up := (priorTuran% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
      G T.vertices T.complete T.maximal
      ((priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) hz)
    have seat := C13Order45FourteenSlots.cap T (.inr four) length hz avoid
    unfold K P
    rw [(priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.slotCount),
        (priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.anchorCount)]
    have k : clique T.a=4 := by rw [four];decide
    omega
  have charges := C13Order44CleanFee.paysRows T D avoid (by omega) 7 (by decide) rows
  have dirt := C13Order44CleanFee.dirtyCap D
  have sizes := Finset.card_union_of_disjoint D.apart
  rw [D.cover,width] at sizes
  have table : ∀ a : Fin 28,a.val*(27-a.val)≤182 := by decide +kernel
  have product := table ⟨D.A.card,by omega⟩
  change D.A.card*(27-D.A.card)≤182 at product
  rw [show 27-D.A.card=D.B.card by omega] at product
  have k : clique T.a=4 := by rw [four];decide
  rw [width] at charges
  have billed : ∑ z∈W,(row G (K∪P) z).card ≤
      118+3*(W \ C13Order44CleanFee.clean D).card := by
    change (∑ z∈W,(row G (K∪P) z).card)≤
      4*27+2*(clique T.a-2)+6+(7-4)*(W \ C13Order44CleanFee.clean D).card at charges
    have feeEquation : 4*27+2*(clique T.a-2)+6=118 := by omega
    rw [feeEquation,show 7-4=3 by decide] at charges
    exact charges
  rw [show C13SmallCliqueDenseRows.fixed T.a 3=55 by rw [four];decide] at base
  change 171≤G.edgeCountIn W.toList at high
  change G.edgeCount≤55+G.edgeCountIn W.toList+∑ z∈W,(row G (K∪P) z).card at base
  have present := D.product
  omega

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (four : T.a=1)
    (length : T.route.length=14) (width : (exterior T).card=size T.a)
    (avoid : ¬G.ContainsCycle 13) (dense : 386≤G.edgeCount) : False := by
  have w : (exterior T).card=27 := width.trans (by rw [four];decide)
  by_cases high : 171≤G.edgeCountIn (exterior T).toList
  · exact denseCase T four length w avoid dense high
  have sparse : G.edgeCountIn (exterior T).toList≤170 := by omega
  rcases C13Order45MaxChord.recruit T with empty|hit
  · exact case_of_cap T four length width avoid dense sparse none 0 rfl
      (by simpa only [length,Nat.add_zero] using C13Order45MaxChord.straight T empty)
      (straightCheck T.a four)
  obtain ⟨P⟩ := hit
  have codeFit : P.code<64 := Finset.mem_range.mp (Finset.mem_filter.mp P.exists_edge).1
  have bounded := C13Order45MaxChord.small P
  have narrow : G.edgeCountIn (pathSet T).toList≤
      14+(C13Order45MaxChord.candidates (threshold T.a) 14 P.code).length := by
    have estimate := C13Order45MaxChord.paid P
    rw [length] at estimate
    exact estimate.trans (Nat.add_le_add_left (List.toFinset_card_le _) _)
  have broad := C13SmallCliqueTightChords.paid T 3 length.symm
  rw [length] at broad
  have tight : G.edgeCountIn (pathSet T).toList≤14+charge T.a P.code := by
    unfold charge
    rw [←Nat.add_min_add_left]
    exact le_min broad narrow
  have pairing : (some (C13Order45MaxChord.actual P) : Option (C13Order45AnchorProfile.Chord T)).map
      (fun c=>(c.a.val,c.b.val))=some (shape P.code) := by
    dsimp [shape]
    rw [C13Order45MaxChord.actualLeft P,C13Order45MaxChord.actualRight P,length]
  exact case_of_cap T four length width avoid dense sparse (some (C13Order45MaxChord.actual P)) _ pairing tight
    (chordCheck T.a four ⟨P.code,codeFit⟩ bounded)

#print axioms excludes
end Erdos556External.C13Order46FourFourteen
