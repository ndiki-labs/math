module
public meta import Lean.PrivateName
import all C13Order49FiveSixNumbers

/-! Christian Hissibini, private. Use the actual disjoint cuts for five
or six deleted pentagons in a dense block of order 49. -/
namespace Erdos556External.C13Order49FiveSixPentagons
open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation edge_count)
open C13BipartiteDefects (side size_sum oriented defects)
open C13PentagonPartitionBudget (image block)
open C13PartitionEdgeLedger (directed)
open C13RimCutContacts (count symmetric)
open C13Order47AttachmentSums (charge)
open C13Order49ThreePentagonNumbers (path)
open C13Order49FourPentagonNumbers (shoreLoss)
open C13Order49FiveSixNumbers (cutCap loss)
open C13LateSupportLedger (delta)
open C13LateWindowSchedule (credit)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384

macro "fiveSixPrivate%" mod:ident name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore mod.getId name.getId))

noncomputable local instance {t : Nat} : Fintype (Option (Fin t)) :=
  C13PentagonPartitionBudget.optionFintype

theorem excludes {m t : Nat} (G : Graph 49) (F : Fin m ↪ Fin 49)
    (chain : C13TerminalChain.Chain G m F (List.replicate t 5)) (within : t=5 ∨ t=6)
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
  have mSize : m=49-5*t := by
    have h := C13TerminalCharges.Chain.size chain
    simp only [List.sum_replicate,Nat.nsmul_eq_mul] at h
    omega
  have positive : 0<m := by omega
  have size : a+b=m := size_sum part c
  change a≤b at sorted
  change b≤20 at small
  have L := oriented H part proper c
  have R := oriented H part proper (!c)
  rw [edge_count] at L R
  rw [Bool.not_not,Nat.mul_comm b a] at R
  change e+(∑ x∈side part c,(defects H part c x).card)=a*b at L
  change e+(∑ x∈side part (!c),(defects H part (!c) x).card)=a*b at R
  have fit : e≤a*b := by omega
  have leftDebt : (∑ x∈side part c,(defects H part c x).card)≤d := by dsimp [d];omega
  have rightDebt : (∑ x∈side part (!c),(defects H part (!c) x).card)≤d := by dsimp [d];omega
  obtain ⟨wholePath⟩ := C13Order48PathOrders.recruit J part c proper sorted positive
  let walk := (fiveSixPrivate% C13Order49ThreePentagons Erdos556External.C13Order49ThreePentagons.keep)
    wholePath (min_le_right 29 (C13Order48PathOrders.order a b e))
  have qPos : 0<q := lt_min (by decide)
    ((fiveSixPrivate% C13Order49ManyPentagons Erdos556External.C13Order49ManyPentagons.order_positive) a b e)
  have qSmall : q≤29 := min_le_left _ _
  obtain ⟨P,apart,clean,cover⟩ := C13PentagonPartitionBudget.realize chain
  obtain ⟨U,uSub,uRoutes,uGain⟩ := C13Order48ShoreSaving.select H part c d leftDebt
  obtain ⟨V,vSub,vRoutes,vGain⟩ := C13Order48ShoreSaving.select H part (!c) d rightDebt
  have uAvail : C13Order48ShoreSaving.saving a b d≤U.card-1 := uGain
  have vAvail : C13Order48ShoreSaving.saving b a d≤V.card-1 := by simpa only [Bool.not_not] using vGain
  let bill (i : Fin t) := ∑ x : Fin m,charge (P i) F x
  let fee := ∑ i : Fin t,bill i
  let cuts := ∑ i : Fin t,∑ j∈Finset.univ.erase i,count (P i) (P j)
  have chargeEq (i : Fin t) : directed G (image (P i).vertices) (image F)=bill i :=
    (fiveSixPrivate% C13PentagonTerminalContacts Erdos556External.C13PentagonTerminalContacts.count_on)
      (P i) F Finset.univ
  have partition := C13Order47PureLedger.actual_partition G P F short @apart clean cover
  simp only [chargeEq] at partition
  change 2*G.edgeCount≤2*e+10*t+cuts+2*fee at partition
  have joint := Finset.card_le_card (Finset.subset_univ (U∪V))
  rw [Finset.card_union_of_disjoint (C13Order46ShoreRoutes.opposite_disjoint part c uSub vSub),
    Finset.card_univ,Fintype.card_fin] at joint
  have individual (i : Fin t) : bill i+shoreLoss a b e≤2*m := by
    have first := C13PurePentagonBudget.cut G (P i) F short avoid (clean i) U V
      (C13Order46ShoreRoutes.opposite_disjoint part c uSub vSub)
      (fun x hx y hy ne=>uRoutes hx hy ne) (fun x hx y hy ne=>vRoutes hx hy ne)
    rw [chargeEq] at first
    change bill i+(C13Order48ShoreSaving.saving a b d+C13Order48ShoreSaving.saving b a d)≤2*m
    omega
  have sum := Finset.sum_le_sum (s:=Finset.univ) fun i _=>individual i
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,Nat.nsmul_eq_mul,
    Nat.nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at sum
  change fee+t*shoreLoss a b e≤t*(2*m) at sum
  rw [Nat.mul_comm t (2*m)] at sum
  have base := C13LateWindowSchedule.pays G P F short avoid @apart clean walk qPos (qSmall.trans (by decide))
  have flip : (∑ x : Fin m,∑ i : Fin t,(touches (P i) (F x)).card)=fee := Finset.sum_comm
  rw [flip] at base
  change credit t (delta P) q+fee≤2*(m*t) at base
  have deltaFit : delta P≤t := Finset.sup_le fun S _ =>
    (Nat.sub_le _ _).trans (by simpa using Finset.card_le_univ S)
  have finish (matched : Bool) (cap : cuts≤cutCap t matched)
      (deficit : delta P≤(if matched then t-4 else t)) : False := by
    have rebate : credit t (if matched then t-4 else t) q≤credit t (delta P) q := by
      obtain ⟨A,mem,value⟩ := C13LateWindowSchedule.reaches t (if matched then t-4 else t) q
      have point (W : C13LateWindowSchedule.Window) :
          W.credit t (if matched then t-4 else t)≤W.credit t (delta P) := by
        cases W <;> simp only [C13LateWindowSchedule.Window.credit] <;> omega
      have all (xs : List C13LateWindowSchedule.Window) :
          (xs.map (C13LateWindowSchedule.Window.credit t (if matched then t-4 else t))).sum≤
          (xs.map (C13LateWindowSchedule.Window.credit t (delta P))).sum := by
        induction xs with
        | nil => rfl
        | cons x rest ih => exact Nat.add_le_add (point x) ih
      have folded (xs : List Nat) (start entry : Nat) (present : entry∈xs) :
          entry≤xs.foldl max start := by
        have floor (ts : List Nat) (a : Nat) : a≤ts.foldl max a := by
          induction ts generalizing a with
          | nil => rfl
          | cons u rest ih => exact (Nat.le_max_left a u).trans (ih _)
        induction xs generalizing start with
        | nil => simp at present
        | cons x rest ih =>
          rcases List.mem_cons.mp present with rfl|h
          · exact (Nat.le_max_right start entry).trans (floor _ _)
          exact ih _ h
      rw [value]
      exact (all A).trans (folded _ _ _ (List.mem_map.mpr ⟨A,mem,rfl⟩))
    have ceiling := C13Order49FiveSixNumbers.strict t a b e within (size.trans mSize) sorted small fit matched
    rw [size] at ceiling
    have tabs : 2*m*t=2*(m*t) := Nat.mul_assoc _ _ _
    rw [tabs] at ceiling sum
    change 2*e+10*t+cutCap t matched+2*(2*(m*t)-
      max (t*shoreLoss a b e) (credit t (if matched then t-4 else t) q))<784 at ceiling
    clear * - dense ceiling partition base sum cap rebate
    omega
  rcases C13LateDisjointCuts.budgets (by omega : 4≤t) G P short avoid @apart with smallCuts|⟨cutBound,deficit⟩
  · exact finish false smallCuts deltaFit
  exact finish true cutBound deficit

#print axioms excludes
end Erdos556External.C13Order49FiveSixPentagons
