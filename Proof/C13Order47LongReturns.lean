module
import all C13Order46AnchorsByEnds
import all C13Order45MarkedSlotFee
import all C13Order45CutBound
import all C13Order47LongLightCharge
import all C13ExteriorFourPathBound
import all C13Order45TuranReturn

/-! Christian Hissibini, private. Count the real marked and light
shores after excluding prescribed returns between the high light rows. -/
namespace Erdos556External.C13Order47LongReturns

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
open C13Order47LongContactPaths (len crown ret)
open C13Order47LongLightCharge (high)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def shape (mode : Fin 5) (c : Nat) : Nat × Nat := (c/8,len mode-c%8)

private def q (mode : Fin 5) : Nat := if mode.val<2 then 4 else if mode=4 then 1 else 3

private def contactCap (mode : Fin 5) : Nat :=
  if mode=4 then 23 else C13SmallCliqueShortContactCap.cap (crown mode) (len mode)

private def fee (mode : Fin 5) (anchorFee : Nat) : Nat :=
  (RamseyC9.edgePairs (clique (crown mode))).length+len mode+anchorFee

def size (mode : Fin 5) : Nat := 46-clique (crown mode)-len mode

private def index (mode : Fin 5) : Fin 12 := ⟨len mode-11,(by decide : ∀ m : Fin 5,len m-11<12) mode⟩

private def charge (mode : Fin 5) (c : Nat) : Nat :=
  min (C13SmallCliqueTightChords.cap (crown mode) (index mode))
    (C13Order45MaxChord.candidates (threshold (crown mode)) (len mode) c).length

private def tariff (mode : Fin 5) (chords : Nat) (b : Option (Nat × Nat)) (contact : Nat) : Nat × Nat × Nat × Nat :=
  let base := min 4 (count (threshold (crown mode)) (len mode) 0 b)
  (chords,base,min base (count (threshold (crown mode)) (len mode) (q mode) b),contact)

private def possible (mode : Fin 5) : List (Nat × Nat × Nat × Nat) :=
  (tariff mode 0 none (contactCap mode) :: ((List.range 64).filter
    (fun c=>decide (C13Order45MaxChord.skip c≤threshold (crown mode)-2))).map
    (fun c=>tariff mode (charge mode c) (some (shape mode c)) (contactCap mode))).eraseDups

private def score (mode : Fin 5) (R : Nat × Nat × Nat × Nat) (m h u : Nat) : Nat :=
  let w := size mode
  let a := crown mode
  let k := clique a
  let t := threshold a
  let d := degree a-1
  let l := w-m
  let r := l-u
  let em := min ((t-1)*m/2) (min (SimpleGraph.turanNumber m k)
    ((q mode-1)*(m-h)/2+h*(m-h)+h*(h-1)/2))
  let el := min (C13SmallCliqueExteriorCaps.cap l) (min (SimpleGraph.turanNumber l k)
    ((ret mode-1)*u/2+u*r+SimpleGraph.turanNumber r k))
  let normal := min (m*l) (max (d*(w-2*d)+d*d) (d*w+l-d*(d+1)))
  let cut := if q mode=4 ∧ h=0 then min normal (m+2*l) else normal
  let whole := if ret mode=2 then min (C13SmallCliqueExteriorCaps.cap w)
    (C13SmallCliqueExteriorCaps.cap (w-u)+(w-u)+u/2)
    else if ret mode=4 then min (C13SmallCliqueExteriorCaps.cap w)
      (C13SmallCliqueExteriorCaps.cap (w-u)+3*u/2+u+2*(w-u)) else C13SmallCliqueExteriorCaps.cap w
  fee mode R.2.2.2+R.1+min whole (em+cut+el)+
    (k-1+R.2.1)*(m-h)+(k-1+R.2.2.1)*h+5*l+u

private def Check (mode : Fin 5) (R : Nat × Nat × Nat × Nat) : Prop :=
  ∀ (m : Fin (size mode+1)) (h : Fin (m.val+1)) (u : Fin (size mode-m.val+1)),
    score mode R m.val h.val u.val<389

private instance (mode : Fin 5) (R : Nat × Nat × Nat × Nat) : Decidable (Check mode R) := by
  unfold Check
  infer_instance

private def dominant : Fin 5 → List (Nat × Nat × Nat × Nat)
  | 0 => [(6,4,4,18),(8,4,2,18),(12,4,0,18)]
  | 1 => [(1,4,4,27),(3,4,3,27),(6,4,2,27),(10,4,0,27)]
  | 2 => [(1,4,4,44),(3,4,3,44),(6,4,2,44),(9,4,0,44)]
  | 3 => [(1,4,4,48),(3,4,3,48),(6,4,2,48),(9,4,0,48)]
  | _ => [(8,4,4,23),(9,4,2,23)]

private def PaidBy (a b : Nat × Nat × Nat × Nat) : Prop :=
  a.1≤b.1 ∧ a.2.1≤b.2.1 ∧ a.2.2.1≤b.2.2.1 ∧ a.2.2.2≤b.2.2.2

private instance (a b : Nat × Nat × Nat × Nat) : Decidable (PaidBy a b) := by
  unfold PaidBy
  infer_instance

private theorem covered : ∀ mode : Fin 5,∀ R∈(possible mode).toFinset,
    ∃ Q∈(dominant mode).toFinset,PaidBy R Q := by decide +kernel

private theorem bounds (mode : Fin 5) : (dominant mode).all (fun R=>decide (Check mode R))=true := by
  fin_cases mode <;> simp only [Check,score,SimpleGraph.turanNumber_eq] <;> decide +kernel

private theorem score_mono (mode : Fin 5) {R Q : Nat × Nat × Nat × Nat} (h : PaidBy R Q)
    (m a u : Nat) : score mode R m a u≤score mode Q m a u := by
  obtain ⟨chords,site₁,site₂,paid⟩ := h
  have left := Nat.mul_le_mul_right (m-a)
    (Nat.add_le_add_left site₁ (clique (crown mode)-1))
  have right := Nat.mul_le_mul_right a
    (Nat.add_le_add_left site₂ (clique (crown mode)-1))
  simp only [score,fee]
  omega

private theorem checked (mode : Fin 5) {R : Nat × Nat × Nat × Nat}
    (seen : R∈possible mode) : Check mode R := by
  obtain ⟨Q,here,pays⟩ := covered mode R (List.mem_toFinset.mpr seen)
  have bound := of_decide_eq_true (List.all_eq_true.mp (bounds mode) Q (List.mem_toFinset.mp here))
  change Check mode Q at bound
  intro m h u
  exact (score_mono mode pays m.val h.val u.val).trans_lt (bound m h u)

private theorem case_of_cap {n : Nat} {G : Graph n} (T : Triangular G) (mode : Fin 5)
    (tag : T.a=crown mode) (length : T.route.length=len mode) (width : (exterior T).card=size mode)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount)
    (C : Option (C13Order45AnchorProfile.Chord T)) {b : Option (Nat × Nat)} (chord : Nat)
    (identified : C.map (fun c=>(c.a.val,c.b.val))=b)
    (pathCap : G.edgeCountIn (pathSet T).toList≤len mode+chord)
    (contact : Nat) (anchors : directed G (pathSet T) (cliqueSet T.vertices)≤contact)
    (check : Check mode (tariff mode chord b contact)) : False := by
  classical
  let W := exterior T
  let M := marked T
  let L := light T
  let rQ := q mode
  let E := endpoints G W M rQ
  let H := high T
  let S := L \ H
  let K := cliqueSet T.vertices
  let P := pathSet T
  let f (z : Fin n) := (row G K z).card+(row G P z).card
  have wSize : W.card=size mode := width
  have wBound : size mode≤34 := (by decide : ∀ m : Fin 5,size m≤34) mode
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
  change G.edgeCountIn P.toList≤len mode+chord at pathCap
  change directed G P K≤contact at anchors
  have cash : G.edgeCount≤fee mode contact+chord+G.edgeCountIn W.toList+(∑ z∈W,f z) := by
    unfold fee
    rw [←tag]
    omega
  have fEq (z : Fin n) : f z=(attachments G T.vertices z).card+(slots T.route z).card := by
    unfold f P K
    rw [(priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.slotCount),
      (priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.anchorCount)]
  have brief : T.route.length≤22 := length.trans_le ((by decide : ∀ m : Fin 5,len m≤22) mode)
  have slotEq (k : Nat) :
      count (threshold T.a) T.route.length k (C.map (fun c=>(c.a.val,c.b.val)))=count (threshold T.a) (len mode) k b := by
    rw [identified,length]
  have anchorFee (z) (hz : z∈W) : (attachments G T.vertices z).card≤clique T.a-1 :=
    (priorTuran% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
      G T.vertices T.complete T.maximal
      ((priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) hz)
  have onMark (z : Fin n) (hz : z∈M) :
      f z≤clique T.a-1+min 4 (count (threshold T.a) (len mode) 0 b) := by
    have s4 := C13SmallCliqueRowBounds.marked_row T brief hz
    have cs := C13Order45MarkedSlotFee.zero T C hz
    rw [fEq]
    exact Nat.add_le_add (anchorFee z (mSub hz)) (le_min s4 (cs.trans_eq (slotEq 0)))
  have onEnd (z : Fin n) (hz : z∈E) :
      f z≤clique T.a-1+min (min 4 (count (threshold T.a) (len mode) 0 b)) (count (threshold T.a) (len mode) rQ b) := by
    have mk := eSub hz
    have cs := C13Order45MarkedSlotFee.endpoint T C hz
    have byPath := Nat.add_le_add (anchorFee z (mSub mk)) (cs.trans_eq (slotEq rQ))
    rw [←fEq] at byPath
    exact (le_min (onMark z mk) byPath).trans_eq (Nat.add_min_add_left _ _ _)
  obtain ⟨lightFees,withinLight,wholeCut,wholeCutFour⟩ :=
    C13Order47LongLightCharge.paid T mode length tag avoid (by omega)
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
  have limit : ∀ m : Fin 5,1≤threshold (crown m) ∧ threshold (crown m)≤10 ∧ 1≤q m ∧
      2*(degree (crown m)-1)≤size m := by decide +kernel
  obtain ⟨first,last,qPos,cutRoom⟩ := limit mode
  have thresholdEq := congrArg threshold tag
  have degreeEq := congrArg degree tag
  rw [←thresholdEq] at first last
  rw [←degreeEq] at cutRoom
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
    ((ret mode-1)*H.card/2+H.card*S.card+SimpleGraph.turanNumber S.card (clique T.a)))
  let baseCut := min (M.card*L.card) (max (d*(size mode-2*d)+d*d) (d*size mode+L.card-d*(d+1)))
  let cut := if q mode=4 ∧ E.card=0 then min baseCut (M.card+2*L.card) else baseCut
  have ownedCut : directed G M L≤cut := by
    have old : directed G M L≤baseCut := cutCap
    unfold cut
    split
    · rename_i conditions
      obtain ⟨q4,noEnd⟩ := conditions
      have noReturn (x : Fin n) (hx : x∈M) (y : Fin n) (hy : y∈M) :
          ¬Nonempty (On (C12ShortCircumference.relation G) 4 x y (↑(M∪L) : Set (Fin n))) := by
        rintro ⟨Q⟩
        rw [cover] at Q
        have cast : On (C12ShortCircumference.relation G) (q mode) x y (↑W : Set (Fin n)) :=
          q4.symm ▸ Q
        have location : x∈E := Finset.mem_filter.mpr ⟨hx,y,hy,⟨cast⟩⟩
        rw [Finset.card_eq_zero.mp noEnd] at location
        exact Finset.notMem_empty _ location
      exact le_min old (C13ExteriorFourPathBound.cuts G M L mL noReturn).2
    exact old
  let global := if ret mode=2 then min (C13SmallCliqueExteriorCaps.cap (size mode))
    (C13SmallCliqueExteriorCaps.cap (size mode-H.card)+(size mode-H.card)+H.card/2)
    else if ret mode=4 then min (C13SmallCliqueExteriorCaps.cap (size mode))
      (C13SmallCliqueExteriorCaps.cap (size mode-H.card)+3*H.card/2+H.card+2*(size mode-H.card))
      else C13SmallCliqueExteriorCaps.cap (size mode)
  have total : G.edgeCountIn W.toList≤min global (em+cut+el) := by
    have leftBound : G.edgeCountIn L.toList≤el := le_min capLight (le_min turanL withinLight)
    have eParts := fullEdges.le.trans
      (Nat.add_le_add (Nat.add_le_add (show G.edgeCountIn M.toList≤em from mCap) leftBound)
        ownedCut)
    have globalBound : G.edgeCountIn W.toList≤global := by
      unfold global
      split
      · rename_i yes
        have shrunk := wholeCut yes
        change G.edgeCountIn W.toList≤C13SmallCliqueExteriorCaps.cap (W.card-H.card)+
          (W.card-H.card)+H.card/2 at shrunk
        rw [wSize] at shrunk
        exact le_min capW shrunk
      split
      · rename_i yes
        have shrunk := wholeCutFour yes
        change G.edgeCountIn W.toList≤C13SmallCliqueExteriorCaps.cap (W.card-H.card)+
          3*H.card/2+H.card+2*(W.card-H.card) at shrunk
        rw [wSize] at shrunk
        exact le_min capW shrunk
      exact capW
    exact le_min globalBound (by omega)
  let m : Fin (size mode+1) := ⟨M.card,by omega⟩
  let h : Fin (m.val+1) := ⟨E.card,by change E.card<M.card+1;omega⟩
  let u : Fin (size mode-m.val+1) := ⟨H.card,by change H.card<size mode-M.card+1;omega⟩
  have refCount : (RamseyC9.edgePairs E.card).length=E.card*(E.card-1)/2 := by
    have eq : ∀ e : Fin 35,(RamseyC9.edgePairs e.val).length=e.val*(e.val-1)/2 := by decide +kernel
    exact eq ⟨E.card,by omega⟩
  have numerical := check m h u
  change score mode (tariff mode chord b contact) M.card E.card H.card<389 at numerical
  simp only [score,tariff] at numerical
  rw [show size mode-M.card=L.card by omega,←sSize,←tag] at numerical
  dsimp only [em,cut,baseCut,el,global,d,rQ] at total
  rw [refCount] at total
  dsimp only [rQ] at endFee
  clear * - dense cash fee sums endFee tailFee lFee total numerical
  omega

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (mode : Fin 5)
    (tag : T.a=crown mode) (length : T.route.length=len mode) (width : (exterior T).card=size mode)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount) : False := by
  have standard : directed G (pathSet T) (cliqueSet T.vertices)≤contactCap mode := by
    unfold contactCap
    split
    · rename_i selected
      have five : T.a=2 := tag.trans (by rw [selected];decide)
      have sixteen : T.route.length=16 := length.trans (by rw [selected];decide)
      apply (C13Order46AnchorsByEnds.paid T).trans
      let e : Fin 17 ≃ C13Order45AnchorProfile.Position T := finCongr (by rw [sixteen])
      rw [←Equiv.sum_comp e (fun i : C13Order45AnchorProfile.Position T=>
        C13Order46AnchorsByEnds.cost T.a T.route.length i.val)]
      change (∑ i : Fin 17,C13Order46AnchorsByEnds.cost T.a T.route.length i.val)≤23
      rw [sixteen,five]
      decide +kernel
    have observed := C13SmallCliqueShortContactCap.paid T avoid
    rw [length,congrArg (fun a=>C13SmallCliqueShortContactCap.cap a (len mode)) tag] at observed
    exact observed
  rcases C13Order45MaxChord.recruit T with empty|hit
  · refine case_of_cap T mode tag length width avoid dense none 0 rfl
      (by simpa only [length,Nat.add_zero] using C13Order45MaxChord.straight T empty)
      _ standard (checked mode ?_)
    unfold possible
    exact List.mem_eraseDups.mpr (List.mem_cons_self ..)
  obtain ⟨P⟩ := hit
  have codeFit : P.code<64 := Finset.mem_range.mp (Finset.mem_filter.mp P.exists_edge).1
  have bounded := C13Order45MaxChord.small P
  have thresholdEq := congrArg threshold tag
  rw [thresholdEq] at bounded
  have narrow : G.edgeCountIn (pathSet T).toList≤
      len mode+(C13Order45MaxChord.candidates (threshold (crown mode)) (len mode) P.code).length := by
    have estimate := C13Order45MaxChord.paid P
    rw [length,thresholdEq] at estimate
    exact estimate.trans (Nat.add_le_add_left (List.toFinset_card_le _) _)
  have qIndex : (index mode).val+11=T.route.length :=
    ((by decide : ∀ m : Fin 5,(index m).val+11=len m) mode).trans length.symm
  have broad := C13SmallCliqueTightChords.paid T (index mode) qIndex
  rw [length,congrArg (fun a=>C13SmallCliqueTightChords.cap a (index mode)) tag] at broad
  have tight : G.edgeCountIn (pathSet T).toList≤len mode+charge mode P.code := by
    unfold charge
    rw [←Nat.add_min_add_left]
    exact le_min broad narrow
  have pairing : (some (C13Order45MaxChord.actual P) : Option (C13Order45AnchorProfile.Chord T)).map
      (fun c=>(c.a.val,c.b.val))=some (shape mode P.code) := by
    dsimp [shape]
    rw [C13Order45MaxChord.actualLeft P,C13Order45MaxChord.actualRight P,length]
  have possibleCode : tariff mode (charge mode P.code) (some (shape mode P.code))
      (contactCap mode)∈possible mode := by
    apply List.mem_eraseDups.mpr
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    exact ⟨P.code,List.mem_filter.mpr ⟨List.mem_range.mpr codeFit,decide_eq_true bounded⟩,rfl⟩
  exact case_of_cap T mode tag length width avoid dense (some (C13Order45MaxChord.actual P))
    _ pairing tight _ standard (checked mode possibleCode)

#print axioms excludes
end Erdos556External.C13Order47LongReturns
