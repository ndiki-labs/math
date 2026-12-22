module
public meta import Lean.PrivateName
import all C13Order49FourPentagonNumbers
import all C13Order48ThresholdContact

/-! Christian Hissibini, private. Exclude four actual deleted pentagons
from the dense block at order 49 when its terminal remainder is bipartite. -/
namespace Erdos556External.C13Order49FourPentagons
open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation edge_count)
open C13BipartiteDefects (side size_sum oriented defects)
open C13PentagonPartitionBudget (image block)
open C13PartitionEdgeLedger (directed)
open C13RimCutContacts (count symmetric)
open C13Order47AttachmentSums (charge)
open C13Order49FourPentagonCuts (total Matching sum4 directed_total)
open C13Order49FourPentagonNumbers (shoreLoss windowLoss attachmentCap)
open C13Order49ThreePentagonNumbers (path)
open C13LateSupportLedger (delta)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384

macro "four49Private%" mod:ident name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore mod.getId name.getId))

noncomputable local instance : Fintype (Option (Fin 4)) :=
  C13PentagonPartitionBudget.optionFintype

theorem excludes {m : Nat} (G : Graph 49) (F : Fin m ↪ Fin 49)
    (chain : C13TerminalChain.Chain G m F [5,5,5,5])
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13) (dense : 392≤G.edgeCount)
    (part : Fin m→Bool) (c : Bool)
    (proper : ∀ x y,(relation (G.induced F F.injective)).Adj x y→part x≠part y)
    (sorted : (side part c).card≤(side part (!c)).card)
    (small : (side part (!c)).card≤20) : False := by
  classical
  let J := G.induced F F.injective
  let H := relation J
  let a := (side part c).card
  let b := (side part (!c)).card
  let e := J.edgeCount
  let d := a*b-e
  let q := path a b e
  have mSize : m=29 := by
    have h := C13TerminalCharges.Chain.size chain
    change 49=m+20 at h
    omega
  have size : a+b=29 := (size_sum part c).trans mSize
  change a≤b at sorted
  change b≤20 at small
  have minA : 9≤a := by omega
  have maxA : a≤14 := by omega
  have L := oriented H part proper c
  have R := oriented H part proper (!c)
  rw [edge_count] at L R
  rw [Bool.not_not] at R
  change e+(∑ x∈side part c,(defects H part c x).card)=a*b at L
  change e+(∑ x∈side part (!c),(defects H part (!c) x).card)=b*a at R
  rw [Nat.mul_comm b a] at R
  have fit : e≤a*b := by omega
  have leftDebt : (∑ x∈side part c,(defects H part c x).card)≤d := by dsimp [d];omega
  have rightDebt : (∑ x∈side part (!c),(defects H part (!c) x).card)≤d := by dsimp [d];omega
  obtain ⟨wholePath⟩ := C13Order48PathOrders.recruit J part c proper sorted (by omega : 0<m)
  let walk := (four49Private% C13Order49ThreePentagons Erdos556External.C13Order49ThreePentagons.keep)
    wholePath (min_le_right 29 (C13Order48PathOrders.order a b e))
  have qPos : 0<q := lt_min (by decide)
    ((four49Private% C13Order49ManyPentagons Erdos556External.C13Order49ManyPentagons.order_positive) a b e)
  have qSmall : q≤29 := min_le_left _ _
  obtain ⟨P,apart,clean,cover⟩ := C13PentagonPartitionBudget.realize (t:=4) chain
  obtain ⟨U,uSub,uRoutes,uGain⟩ := C13Order48ShoreSaving.select H part c d leftDebt
  obtain ⟨V,vSub,vRoutes,vGain⟩ := C13Order48ShoreSaving.select H part (!c) d rightDebt
  have uAvail : C13Order48ShoreSaving.saving a b d≤U.card-1 := uGain
  have vAvail : C13Order48ShoreSaving.saving b a d≤V.card-1 := by simpa only [Bool.not_not] using vGain
  let w := fun i j=>count (P i) (P j)
  let bill (i : Fin 4) := ∑ x : Fin m,charge (P i) F x
  let fee := bill 0+bill 1+bill 2+bill 3
  have chargeEq (i : Fin 4) : directed G (image (P i).vertices) (image F)=bill i :=
    (four49Private% C13PentagonTerminalContacts Erdos556External.C13PentagonTerminalContacts.count_on)
      (P i) F Finset.univ
  have partition := C13Order47PureLedger.actual_partition G P F short @apart clean cover
  rw [directed_total w (fun i j=>symmetric (P i) (P j))] at partition
  simp only [chargeEq,sum4] at partition
  change 2*G.edgeCount≤2*e+40+2*total w+2*fee at partition
  have individual (i : Fin 4) : bill i+shoreLoss a b e≤58 := by
    have first := C13PurePentagonBudget.cut G (P i) F short avoid (clean i) U V
      (C13Order46ShoreRoutes.opposite_disjoint part c uSub vSub)
      (fun x hx y hy ne=>uRoutes hx hy ne) (fun x hx y hy ne=>vRoutes hx hy ne)
    rw [chargeEq] at first
    have joint := Finset.card_le_card (Finset.subset_univ (U∪V))
    rw [Finset.card_union_of_disjoint (C13Order46ShoreRoutes.opposite_disjoint part c uSub vSub),
      Finset.card_univ,Fintype.card_fin] at joint
    change bill i≤2*m-(U.card-1)-(V.card-1) at first
    change bill i+(C13Order48ShoreSaving.saving a b d+C13Order48ShoreSaving.saving b a d)≤58
    omega
  have shorePaid : 4*shoreLoss a b e+fee≤232 := by
    dsimp only [fee]
    have h0 := individual 0
    have h1 := individual 1
    have h2 := individual 2
    have h3 := individual 3
    omega
  have base := C13LateWindowSchedule.pays G P F short avoid @apart clean walk qPos (qSmall.trans (by decide))
  have deltaFit : delta P≤4 := Finset.sup_le fun S _ =>
    (Nat.sub_le _ _).trans (by simpa using Finset.card_le_univ S)
  have saver := (four49Private% C13Order49ManyPentagons Erdos556External.C13Order49ManyPentagons.cheaper)
    4 _ q deltaFit
  simp only [sum4,Finset.sum_add_distrib] at base
  change C13LateWindowSchedule.credit 4 (delta P) q+fee≤2*(m*4) at base
  have basePaid : C13LateWindowSchedule.credit 4 4 q+fee≤232 := by omega
  have paired (i j : Fin 4) (ne : i≠j) (bridge : 2≤w i j) :
      C13Order49PairWindowSchedule.credit q+(bill i+bill j)≤116 := by
    have pay := C13Order49PairWindowSchedule.pair G (P i) (P j) F (apart ne) (clean i) (clean j)
      (by change 2≤count (P i) (P j) at bridge;omega) short avoid walk qPos qSmall
    rw [Finset.sum_add_distrib] at pay
    change C13Order49PairWindowSchedule.credit q+(bill i+bill j)≤4*m at pay
    omega
  have nearlyComplete (shape : 13≤a ∧ d≤2) : fee≤4*b := by
    have pair (i j : Fin 4) (ne : i≠j) : bill i+bill j≤2*b := by
      obtain ⟨p,t,r,s,rp,st,pFit,tFit,deficit,paid⟩ :=
        C13Order48ThresholdContact.account G (P i) (P j) F (apart ne) (clean i) (clean j) short avoid
          part c proper 2 2 4 4 0 (by change 9≤b;omega) (by change 9≤a;omega)
          ⟨by decide,by change 4≤b-2;omega⟩ ⟨by decide,by change 4≤a-2;omega⟩
          (by omega) (by omega) (by omega) (by omega)
      change max (max (C13Order48ThresholdRoutes.cost b 2 4 p r)
        (C13Order48ThresholdRoutes.cost a 2 4 t s))
        (C13Order48ThresholdRoutes.cost b 2 4 p r+C13Order48ThresholdRoutes.cost a 2 4 t s-p*t)≤d at deficit
      have left := (le_max_left ..).trans ((le_max_left ..).trans deficit :
        max (C13Order48ThresholdRoutes.cost b 2 4 p r) (C13Order48ThresholdRoutes.cost a 2 4 t s)≤d)
      have right := (le_max_right ..).trans ((le_max_left ..).trans deficit :
        max (C13Order48ThresholdRoutes.cost b 2 4 p r) (C13Order48ThresholdRoutes.cost a 2 4 t s)≤d)
      have p0 : p=0 := by unfold C13Order48ThresholdRoutes.cost at left;omega
      have t0 : t=0 := by unfold C13Order48ThresholdRoutes.cost at right;omega
      have r0 : r=0 := by omega
      have s0 : s=0 := by omega
      change (∑ x : Fin m, (charge (P i) F x+charge (P j) F x))≤
        C13Order48ThresholdContact.capTwo a b 2 2 4 4 p t r s 0 at paid
      rw [Finset.sum_add_distrib,p0,t0,r0,s0] at paid
      unfold C13Order48ThresholdContact.capTwo at paid
      have useJoint : 6≤a ∧ 6≤b ∧ ((a-4+2≤a ∧ 2*2+6≤b) ∨
          (b-4+2≤b ∧ 2*2+6≤a)) := by omega
      simp only [Nat.add_zero,Nat.sub_zero,Nat.mul_zero,
        show ¬2≤(0 : Nat) by decide,ite_false,max_eq_right sorted,max_eq_left (show 2≤b by omega),
        Nat.zero_add] at paid
      rw [ite_eq_left useJoint] at paid
      exact paid.trans (min_le_right ..)
    have first := pair 0 1 (by decide)
    have second := pair 2 3 (by decide)
    dsimp only [fee]
    omega
  have finish (matching : Bool) (cuts : total w≤(if matching then 40 else 25))
      (checked : windowLoss q matching+fee≤232) : False := by
    have debt : max (4*shoreLoss a b e) (windowLoss q matching)+fee≤232 := by omega
    have attachments : fee≤attachmentCap a b e matching := by
      have ordinary : fee≤232-max (4*shoreLoss a b e) (windowLoss q matching) := by omega
      unfold attachmentCap
      by_cases tight : 13≤a ∧ d≤2
      · rw [ite_eq_left tight]
        exact le_min ordinary (nearlyComplete tight)
      rw [ite_eq_right tight]
      exact ordinary
    have ledger := C13Order49FourPentagonNumbers.strict a b e minA maxA size fit matching
    clear * - dense attachments ledger cuts partition
    omega
  rcases C13Order49FourPentagonCuts.dichotomy G P short avoid @apart with smallCuts|⟨matching,cutBound⟩
  · exact finish false smallCuts (by simpa [windowLoss] using basePaid)
  refine finish true cutBound ?_
  have saved : 2*C13Order49PairWindowSchedule.credit q+fee≤232 := by
    dsimp only [fee]
    rcases matching with ⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩
    · have first := paired 0 1 (by decide) h0
      have second := paired 2 3 (by decide) h1
      omega
    · have first := paired 0 2 (by decide) h0
      have second := paired 1 3 (by decide) h1
      omega
    · have first := paired 0 3 (by decide) h0
      have second := paired 1 2 (by decide) h1
      omega
  change max (C13LateWindowSchedule.credit 4 4 q) (2*C13Order49PairWindowSchedule.credit q)+fee≤232
  omega

#print axioms excludes
end Erdos556External.C13Order49FourPentagons
