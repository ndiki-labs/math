module
public meta import Lean.PrivateName
import all C13Order49ThreePentagonNumbers
import all C13Order49ThreePentagonWindows
import all C13ColourAfterOrder40

/-! Christian Hissibini, private. Exclude a bipartite terminal remainder
after three actual shortest-pentagon deletions in the order-49 block. -/
namespace Erdos556External.C13Order49ThreePentagons

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation edge_count)
open C13BipartiteDefects (side size_sum oriented defects)
open C13PentagonPartitionBudget (image block)
open C13PartitionEdgeLedger (directed)
open C13RimCutContacts (count symmetric)
open C13Order47AttachmentSums (charge)
open C13Order49ThreePentagonNumbers (category cutCeiling path singleShore)
open C13Order49ThreePentagonData (entry limit single)
open C13Order49ThreePentagonBudget (attachmentCeiling paired)
open Erdos556.OddWindows (Path)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "many49%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order49ManyPentagons name.getId))
macro "ledger49%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order49ThreePentagonWindows name.getId))
macro "rimContact49%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonTerminalContacts name.getId))

private def keep {m p q : Nat} {H : Graph m} (P : Path (relation H).Adj p) (small : q≤p) :
    Path (relation H).Adj q := by
  let indices (i : Fin q) : Fin p := ⟨i.val,lt_of_lt_of_le i.isLt small⟩
  refine ⟨P.vertex ∘ indices,P.injective.comp (fun i j eq=>Fin.ext (congrArg (fun k : Fin p=>k.val) eq)),?_⟩
  intro i
  exact P.step ⟨i.val,by have := i.isLt;omega⟩

private theorem cuts_checked :
    ∀ u v w : Fin 11,u.val+v.val+w.val≤20 →
      ¬(8≤u.val ∧ 7≤v.val) → ¬(8≤v.val ∧ 7≤u.val) →
      ¬(8≤u.val ∧ 7≤w.val) → ¬(8≤w.val ∧ 7≤u.val) →
      ¬(8≤v.val ∧ 7≤w.val) → ¬(8≤w.val ∧ 7≤v.val) →
      u.val+v.val+w.val≤cutCeiling (category u.val) (category v.val) (category w.val) := by decide +kernel

noncomputable local instance : Fintype (Option (Fin 3)) :=
  C13PentagonPartitionBudget.optionFintype

theorem excludes {m : Nat} (G : Graph 49) (F : Fin m ↪ Fin 49)
    (chain : C13TerminalChain.Chain G m F [5,5,5])
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13) (dense : 392≤G.edgeCount)
    (part : Fin m→Bool) (c : Bool)
    (proper : ∀ x y,(relation (G.induced F F.injective)).Adj x y→part x≠part y)
    (sorted : (side part c).card≤(side part (!c)).card) (small : (side part (!c)).card≤20) : False := by
  classical
  let J := G.induced F F.injective
  let H := relation J
  let a := (side part c).card
  let b := (side part (!c)).card
  let e := J.edgeCount
  let q := path a b e
  let d := a*b-e
  have mSize : m=34 := by
    have total := C13TerminalCharges.Chain.size chain
    change 49=m+15 at total
    omega
  have sideSize : a+b=34 := (size_sum part c).trans mSize
  change a≤b at sorted
  change b≤20 at small
  have aLow : 14≤a := by omega
  have aHigh : a≤17 := by omega
  have countH : H.edgeCount=e := edge_count _
  have L := oriented H part proper c
  have R := oriented H part proper (!c)
  rw [countH] at L
  rw [countH,Bool.not_not] at R
  change e+(∑ x∈side part c,(defects H part c x).card)=a*b at L
  change e+(∑ x∈side part (!c),(defects H part (!c) x).card)=b*a at R
  rw [Nat.mul_comm b a] at R
  have fit : e≤a*b := by omega
  have stableL : (∑ x∈side part c,(defects H part c x).card)≤d := by dsimp [d];omega
  have stableR : (∑ x∈side part (!c),(defects H part (!c) x).card)≤d := by dsimp [d];omega
  obtain ⟨wholePath⟩ := C13Order48PathOrders.recruit J part c proper sorted (by omega : 0<m)
  let walk := keep wholePath (min_le_right 29 (C13Order48PathOrders.order a b e))
  have qPos : 0<q := lt_min (by decide) ((many49% Erdos556External.C13Order49ManyPentagons.order_positive) a b e)
  have qSmall : q≤29 := min_le_left _ _
  obtain ⟨P,apart,clean,cover⟩ := C13PentagonPartitionBudget.realize (t:=3) chain
  let bill (i : Fin 3) := ∑ x : Fin m,charge (P i) F x
  let u := count (P 0) (P 1)
  let v := count (P 0) (P 2)
  let w := count (P 1) (P 2)
  have sumCuts := C13PentagonTrianglePacking.cuts G P short avoid @apart
  rw [(ledger49% Erdos556External.C13Order49ThreePentagonWindows.tripleSum)
    _ (fun i j=>symmetric (P i) (P j))] at sumCuts
  change 2*(u+v+w)≤C13PentagonTrianglePacking.general 3 at sumCuts
  have nCut : C13PentagonTrianglePacking.general 3=40 := by decide +kernel
  have cutSize (i j : Fin 3) (ne : i≠j) : count (P i) (P j)≤10 := by
    rw [←C13RimCutContacts.cut,C13PartitionEdgeLedger.rim_cross]
    exact C13PentagonCutMatching.count_at_most_ten G (P i) (P j) short (apart ne)
  have overlap (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
      ¬(8≤count (P i) (P j) ∧ 7≤count (P i) (P k)) := by
    rintro ⟨broad,heavy⟩
    rw [←C13RimCutContacts.cut,C13PartitionEdgeLedger.rim_cross] at broad heavy
    exact jk (C13SevenEightPentagonCuts.screened G P short avoid @apart ij ik broad heavy)
  have uv := overlap 0 1 2 (by decide) (by decide) (by decide)
  have vu := overlap 0 2 1 (by decide) (by decide) (by decide)
  have uw := overlap 1 0 2 (by decide) (by decide) (by decide)
  have wu := overlap 1 2 0 (by decide) (by decide) (by decide)
  have vw := overlap 2 0 1 (by decide) (by decide) (by decide)
  have wv := overlap 2 1 0 (by decide) (by decide) (by decide)
  rw [symmetric (P 1) (P 0)] at uw wu
  rw [symmetric (P 2) (P 0),symmetric (P 2) (P 1)] at vw wv
  have cutPay := cuts_checked
    ⟨u,(cutSize 0 1 (by decide)).trans_lt (by decide)⟩
    ⟨v,(cutSize 0 2 (by decide)).trans_lt (by decide)⟩
    ⟨w,(cutSize 1 2 (by decide)).trans_lt (by decide)⟩
    (by change u+v+w≤20;omega) uv vu uw wu vw wv
  change u+v+w≤cutCeiling (category u) (category v) (category w) at cutPay
  have partition := C13Order47PureLedger.actual_partition G P F short @apart clean cover
  rw [(ledger49% Erdos556External.C13Order49ThreePentagonWindows.tripleSum)
    _ (fun i j=>symmetric (P i) (P j))] at partition
  have chargeEq (i : Fin 3) : directed G (image (P i).vertices) (image F)=bill i :=
    (rimContact49% Erdos556External.C13PentagonTerminalContacts.count_on) (P i) F Finset.univ
  simp only [chargeEq,C13Order49ThreePentagonWindows.sum3] at partition
  change 2*G.edgeCount≤2*e+30+2*(u+v+w)+2*(bill 0+bill 1+bill 2) at partition
  have saved := C13LateWindowSchedule.pays G P F short avoid @apart clean walk qPos (qSmall.trans (by decide))
  have deltaFit : C13LateSupportLedger.delta P≤3 := Finset.sup_le fun S _ =>
    (Nat.sub_le _ _).trans (by simpa using Finset.card_le_univ S)
  have saver := (many49% Erdos556External.C13Order49ManyPentagons.cheaper) 3 _ q deltaFit
  simp only [C13Order49ThreePentagonWindows.sum3,Finset.sum_add_distrib] at saved
  change C13LateWindowSchedule.credit 3 (C13LateSupportLedger.delta P) q+
    (bill 0+bill 1+bill 2)≤2*(m*3) at saved
  have applyCredit : G.edgeCount≤e+15+cutCeiling (category u) (category v) (category w)+
      (204-C13LateWindowSchedule.credit 3 3 q) := by omega
  have final := C13Order49ThreePentagonNumbers.last a b e (category u) (category v) (category w)
    aLow aHigh sideSize fit (min_le_right ..) (min_le_right ..) (min_le_right ..)
  by_cases long : 18≤q
  · rw [ite_eq_left long] at final
    obtain ⟨U,uSub,uRoutes,uGain⟩ := C13Order48ShoreSaving.select H part c d stableL
    obtain ⟨V,vSub,vRoutes,vGain⟩ := C13Order48ShoreSaving.select H part (!c) d stableR
    have uAvail : C13Order48ShoreSaving.saving a b d≤U.card-1 := uGain
    have vAvail : C13Order48ShoreSaving.saving b a d≤V.card-1 := by simpa only [Bool.not_not] using vGain
    obtain ⟨p,r,pFit,rFit,paid,marked⟩ := C13Order47PureFinishes.same G F part c proper
      (by omega : 4≤a) (by omega : 4≤b) short avoid
    have both := C13Order49ThreePentagonNumbers.single_limit a b e p r aLow aHigh sideSize fit long pFit rFit paid
    have individual (i : Fin 3) : bill i≤single a e := by
      have first := C13PurePentagonBudget.cut G (P i) F short avoid (clean i) U V
        (C13Order46ShoreRoutes.opposite_disjoint part c uSub vSub)
        (fun x hx y hy ne=>uRoutes hx hy ne) (fun x hx y hy ne=>vRoutes hx hy ne)
      have last := marked (P i) (clean i)
      rw [chargeEq] at first last
      apply le_trans (le_min _ _) both
      · change bill i≤68-C13Order48ShoreSaving.saving a b d-C13Order48ShoreSaving.saving b a d
        have first' : bill i≤68-(U.card-1)-(V.card-1) := by omega
        exact first'.trans ((Nat.sub_le_sub_right (Nat.sub_le_sub_left uAvail _) _).trans (Nat.sub_le_sub_left vAvail _))
      change bill i≤68-C13Order45PureNumbers.saving a b p d-C13Order45PureNumbers.saving b a r d
      change bill i≤2*m-C13Order45PureNumbers.saving a b p d-C13Order45PureNumbers.saving b a r d at last
      omega
    have pair (i j : Fin 3) (ne : i≠j) :
        (∑ x : Fin m,(charge (P i) F x+charge (P j) F x))≤limit a e (category (count (P i) (P j))) := by
      let s := count (P i) (P j)
      let k := category s
      change _≤limit a e k
      cases config : entry a e k with
      | none =>
        have raw := Finset.sum_le_sum (s:=Finset.univ) (fun x _=>
          Nat.add_le_add (C13Order47AttachmentSums.cap G (P i) F short (clean i) x)
            (C13Order47AttachmentSums.cap G (P j) F short (clean j) x))
        simpa [limit,config,Nat.mul_comm,mSize] using raw
      | some pref =>
        obtain ⟨Q,maxFee⟩ := pref
        have checked := C13Order49ThreePentagonNumbers.pair_limit a b e k aLow aHigh sideSize fit
          (min_le_right ..) config
        obtain ⟨hh,ll,lu,hu,lv,hv,ml,mr⟩ := C13Order49ThresholdCheck.parameters a b d k Q maxFee checked
        obtain ⟨p,r,x,y,xFit,yFit,pFit,rFit,pay,cap⟩ :=
          C13Order48ThresholdContact.account G (P i) (P j) F (apart ne) (clean i) (clean j) short avoid
            part c proper Q.h Q.l Q.u Q.v k hh ll ⟨lu,hu⟩ ⟨lv,hv⟩ ml mr
            (fun h=>h.trans_le (min_le_left ..)) (fun h=>h.trans (min_le_left ..))
        have upper := C13Order49ThresholdCheck.bound a b d k Q maxFee p r x y checked pFit rFit xFit yFit pay
        simpa only [limit,config,Option.map_some,Option.getD_some] using cap.trans upper
    have upper := C13Order49ThreePentagonWindows.paid G F P short avoid @apart clean cover walk long qSmall
      (single a e) individual (fun c=>limit a e (category c)) pair
    change G.edgeCount≤e+15+u+v+w+attachmentCeiling m q
      (min (single a e) (2*m-C13PentagonMotifWindows.credit 0 q)) u v w
      (fun c=>limit a e (category c)) at upper
    rw [mSize] at upper
    have normalize (x : Nat) (one : Nat) :
        paired 34 q one x (limit a e (category x))=paired 34 q one (category x) (limit a e (category x)) := by
      unfold paired
      have eq : category x=0 ↔ x=0 := by unfold category; omega
      by_cases h : x=0
      · rw [ite_eq_left h,ite_eq_left (eq.mpr h)]
      rw [ite_eq_right h,ite_eq_right (fun hs=>h (eq.mp hs))]
    let one := min (single a e) (68-C13PentagonMotifWindows.credit 0 q)
    let other := attachmentCeiling 34 q one (category u) (category v) (category w) (limit a e)
    have same : attachmentCeiling 34 q one u v w (fun s=>limit a e (category s))=other := by
      simp only [other,attachmentCeiling,normalize]
    change G.edgeCount≤e+15+u+v+w+attachmentCeiling 34 q one u v w (fun s=>limit a e (category s)) at upper
    rw [same] at upper
    let cap := e+15+cutCeiling (category u) (category v) (category w)
    have exactUpper : G.edgeCount≤cap+other := by
      change G.edgeCount≤e+15+cutCeiling (category u) (category v) (category w)+other
      omega
    let raw := 204-C13LateWindowSchedule.credit 3 3 q
    change cap+min raw other<392 at final
    change G.edgeCount≤cap+raw at applyCredit
    by_cases low : raw≤other
    · rw [min_eq_left low] at final
      exact (Nat.not_lt_of_ge (dense.trans applyCredit)) final
    rw [min_eq_right (by omega : other≤raw)] at final
    exact (Nat.not_lt_of_ge (dense.trans exactUpper)) final
  rw [ite_eq_right long] at final
  change e+15+cutCeiling (category u) (category v) (category w)+
    (204-C13LateWindowSchedule.credit 3 3 q)<392 at final
  exact (Nat.not_lt_of_ge (dense.trans applyCredit)) final

#print axioms excludes
end Erdos556External.C13Order49ThreePentagons

