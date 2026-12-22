module
import all C13ShortReturnAnchorBudget
import all C13Order45LightSeparation
import all C13Order46ShortLightProfiles

/-! Christian Hissibini, private. Account for marked returns and light attachments
on the actual exterior of a short return at order 47. -/
namespace Erdos556External.C13Order47ShortBudget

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
open C13Order45AnchorProfile (Chord)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def edgeCap (a : Fin 3) (w q limit debit m h u : Nat) : Nat :=
  let l := w-m
  let r := l-u
  let d := degree a-1
  let em := min (C13SmallCliqueExteriorCaps.cap m)
    (min ((threshold a-1)*m/2-debit) (min (SimpleGraph.turanNumber m (clique a))
      ((q-1)*(m-h)/2+h*(m-h)+h*(h-1)/2)))
  let el := min (C13SmallCliqueExteriorCaps.cap l) (min (SimpleGraph.turanNumber l (clique a))
    (SimpleGraph.turanNumber r (clique a)+r))
  let cut := min (m*l) (max (d*(w-2*d)+d*d) (d*w+l-d*(d+1)))
  min limit (em+el+cut)

def score (a : Fin 3) (w q limit debit lightMin core base reached m h u : Nat) : Nat :=
  core+edgeCap a w q limit debit m h u+base*(m-h)+reached*h+(lightMin-1)*(w-m-u)+5*u

theorem ledger {n : Nat} {G : Graph n} (T : Triangular G)
    {chord contact : Nat}
    (pathCap : G.edgeCountIn (pathSet T).toList≤T.route.length+chord)
    (anchors : directed G (pathSet T) (cliqueSet T.vertices)≤contact)
    (f : Fin n→Nat)
    (fEq : ∀ z,f z=(attachments G T.vertices z).card+(slots T.route z).card) :
    G.edgeCount≤(RamseyC9.edgePairs (clique T.a)).length+T.route.length+chord+contact+
      G.edgeCountIn (exterior T).toList+(∑ z∈exterior T,f z) := by
  classical
  let W := exterior T
  let K := cliqueSet T.vertices
  let P := pathSet T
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
  have sameFee (z : Fin n) : (row G K z).card+(row G P z).card=f z := by
    rw [fEq]
    unfold K P
    rw [(priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.slotCount),
      (priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.anchorCount)]
  have cuts : directed G W (K∪P)=∑ z∈W,f z := by
    have distribute : directed G W (K∪P)=directed G W K+directed G W P := by
      simp only [symmetric G W,directed_rows,Finset.sum_union kP]
    rw [distribute,directed_rows,directed_rows,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun z _=>sameFee z)
  have key : K.card=clique T.a := by
    change (Finset.univ.map T.vertices).card=clique T.a
    rw [Finset.card_map,Finset.card_univ,Fintype.card_fin]
  have complete := C13CliqueNineShortBudget.edges_cap G K
  rw [key] at complete
  rw [cuts] at ledger
  change G.edgeCountIn K.toList≤(RamseyC9.edgePairs (clique T.a)).length at complete
  change G.edgeCountIn P.toList≤T.route.length+chord at pathCap
  change directed G P K≤contact at anchors
  change G.edgeCount≤(RamseyC9.edgePairs (clique T.a)).length+T.route.length+chord+contact+
    G.edgeCountIn W.toList+(∑ z∈W,f z)
  omega

theorem sparse {n : Nat} {G : Graph n} (T : Triangular G) (C : Option (Chord T))
    {w q limit debit lightMin chord contact : Nat} (width : (exterior T).card=w) (fit : w≤34)
    (brief : T.route.length≤22) (room : 2*(degree T.a-1)≤w) (qPos : 1≤q)
    (pathCap : G.edgeCountIn (pathSet T).toList≤T.route.length+chord)
    (anchors : directed G (pathSet T) (cliqueSet T.vertices)≤contact)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount)
    (sparse : G.edgeCountIn (exterior T).toList≤limit)
    (f : Fin n→Nat)
    (fEq : ∀ z,f z=(attachments G T.vertices z).card+(slots T.route z).card)
    (markLimit : C13SmallCliqueMarkedPathBound.Free G (marked T) (threshold T.a) →
      G.edgeCountIn (marked T).toList≤(threshold T.a-1)*(marked T).card/2-debit)
    (topMark : ∀ z∈marked T,f z≤6) (topLight : ∀ z∈light T,f z≤5)
    (separated : ∀ {x y},x∈light T→y∈light T→lightMin≤f x→lightMin≤f y→∀ s : Fin 2,
      On (relation G) (s.val+1) x y (↑(exterior T) : Set (Fin n))→False)
    (check :
      let addr := C.map (fun c=>(c.a.val,c.b.val))
      let base := min 6 (clique T.a-1+min 4 (count (threshold T.a) T.route.length 0 addr))
      let reached := min base (clique T.a-1+count (threshold T.a) T.route.length q addr)
      ∀ m h u : Nat,m≤w→h≤m→u≤w-m→h≠1→
        score T.a w q limit debit lightMin ((RamseyC9.edgePairs (clique T.a)).length+T.route.length+chord+contact)
          base reached m h u<389) : False := by
  let core := (RamseyC9.edgePairs (clique T.a)).length+T.route.length+chord+contact
  let addr := C.map (fun c=>(c.a.val,c.b.val))
  let base := min 6 (clique T.a-1+min 4 (count (threshold T.a) T.route.length 0 addr))
  let reached := min base (clique T.a-1+count (threshold T.a) T.route.length q addr)
  classical
  let W := exterior T
  let M := marked T
  let L := light T
  let E := endpoints G W M q
  let K := cliqueSet T.vertices
  let P := pathSet T
  have wSize : W.card=w := width
  have mSub : M⊆W := Finset.filter_subset _ _
  have lSub : L⊆W := Finset.sdiff_subset
  have mL : Disjoint M L := Finset.disjoint_left.mpr (fun _ s t=>(Finset.mem_sdiff.mp t).2 s)
  have cover : M∪L=W := Finset.union_sdiff_of_subset mSub
  have sizes := Finset.card_union_of_disjoint mL
  rw [cover,wSize] at sizes
  have eSub : E⊆M := Finset.filter_subset _ _
  have eSize := Finset.card_le_card eSub
  have cash : G.edgeCount≤core+G.edgeCountIn W.toList+(∑ z∈W,f z) :=
    ledger T pathCap anchors f fEq
  have anchorFee (z) (hz : z∈W) : (attachments G T.vertices z).card≤clique T.a-1 :=
    (priorTuran% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
      G T.vertices T.complete T.maximal
      ((priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) hz)
  have onMark (z : Fin n) (hz : z∈M) : f z≤base := by
    have smallSlots := C13SmallCliqueRowBounds.marked_row T brief hz
    have cs := C13Order45MarkedSlotFee.zero T C hz
    have bound := Nat.add_le_add (anchorFee z (mSub hz)) (le_min smallSlots cs)
    rw [←fEq] at bound
    exact le_min (topMark z hz) bound
  have onEnd (z : Fin n) (hz : z∈E) : f z≤reached := by
    have cs := C13Order45MarkedSlotFee.endpoint T C hz
    have bound := Nat.add_le_add (anchorFee z (mSub (eSub hz))) cs
    rw [←fEq] at bound
    exact le_min (onMark z (eSub hz)) bound
  have smaller : ¬∃ F : Fin (clique T.a+1) ↪ Fin n,∀ i j,i≠j→G.adj (F i) (F j)=true :=
    T.maximal
  obtain ⟨u,uSmall,lightEdges,lFee⟩ := C13Order45LightSeparation.budget (r:=clique T.a)
    G W L lSub f 5 lightMin topLight smaller separated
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
  have lengths : ∀ a : Fin 3,1≤threshold a ∧ threshold a≤10 := by decide +kernel
  have first := (lengths T.a).1
  have last := (lengths T.a).2
  have free : C13SmallCliqueMarkedPathBound.Free G M (threshold T.a) := by
    rintro x y ⟨Q⟩
    exact C13Order45ReturnCounts.noMarkedReturn T avoid le_rfl last
      (head_mem Q) (tail_mem Q) ⟨⟨Q.path,fun i=>mSub (Q.contained i)⟩⟩
  have reachedEdges := C13Order45ReturnCounts.markedBound G W M mSub q qPos
  change G.edgeCountIn M.toList≤(q-1)*(M.card-E.card)/2+E.card*(M.card-E.card)+
    (RamseyC9.edgePairs E.card).length at reachedEdges
  have cuts := C13Order45CutBound.actual T avoid (by rw [←sizes];exact room)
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
  have mTop := markLimit free
  have mOwn := C13SmallCliqueExteriorCaps.paid G M (by omega) avoid
  have mCap := le_min mOwn (le_min mTop (le_min turanM reachedEdges))
  have cutCap := le_min product cuts
  have lOwn := C13SmallCliqueExteriorCaps.paid G L (by omega) avoid
  have lCap := le_min lOwn (le_min turanL lightEdges)
  have eParts := Nat.add_le_add (Nat.add_le_add mCap lCap) cutCap
  have edgeBound : G.edgeCountIn W.toList≤edgeCap T.a w q limit debit M.card E.card u := by
    have refCount : (RamseyC9.edgePairs E.card).length=E.card*(E.card-1)/2 := by
      have eq : ∀ e : Fin 35,(RamseyC9.edgePairs e.val).length=e.val*(e.val-1)/2 := by decide +kernel
      exact eq ⟨E.card,by omega⟩
    rw [refCount] at eParts
    unfold edgeCap
    dsimp only
    rw [show w-M.card=L.card by omega]
    exact le_min sparse (fullEdges.le.trans eParts)
  have noOne : E.card≠1 := by
    intro eq
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<E.card by omega)
    obtain ⟨xMark,y,yMark,⟨P⟩⟩ := Finset.mem_filter.mp hx
    let reverse : On (C12ShortCircumference.relation G) q y x (↑W : Set (Fin n)) :=
      ⟨P.path.reverse,fun i=>P.contained (Fin.rev i)⟩
    have hy : y∈E := Finset.mem_filter.mpr ⟨yMark,x,xMark,⟨reverse⟩⟩
    have same : x=y := Finset.card_le_one.mp (by omega : E.card≤1) x hx y hy
    have separated : (0 : Fin (q+1))≠Fin.last q := by
      intro eq
      have val := congrArg Fin.val eq
      simp only [Fin.val_zero,Fin.val_last] at val
      omega
    have ends : P.path.vertex 0=P.path.vertex (Fin.last q) := P.path.first.trans (same.trans P.path.last.symm)
    exact separated (P.path.injective ends)
  have strictly := check M.card E.card u (by omega) eSize (by omega) noOne
  change score T.a w q limit debit lightMin core base reached M.card E.card u<389 at strictly
  unfold score at strictly
  rw [show w-M.card=L.card by omega] at strictly
  clear * - cash fee sums endFee tailFee lFee edgeBound strictly dense
  omega

#print axioms sparse
end Erdos556External.C13Order47ShortBudget
