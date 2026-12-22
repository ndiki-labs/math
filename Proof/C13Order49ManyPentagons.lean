module
public meta import Lean.PrivateName
import all C13PentagonTrianglePacking
import all C13Order48PathOrders
import all C13LateWindowSchedule

/-! Christian Hissibini, private. Exclude seven or more removed
pentagons when the physical remainder of the order-49 block is bipartite. -/
namespace Erdos556External.C13Order49ManyPentagons

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation edge_count)
open C13TerminalChain (Chain)
open C13PentagonTrianglePacking (general)
open C13BipartiteDefects (side oriented size_sum)
open C13PentagonPartitionBudget (image)
open C13PartitionEdgeLedger (directed)
open C13LateWindowSchedule (credit reaches)
open C13LateSupportLedger (delta)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

macro "order49Contacts%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonTerminalContacts name.getId))

private abbrev ceiling (t a b e : Nat) : Prop :=
  2*e+10*t+general t+4*((a+b)*t) < 784+2*credit t t (C13Order48PathOrders.order a b e)

private def rows (t : Nat) : Bool :=
  if 7≤t then
    let m := 49-5*t
    (List.range (m/2+1)).all fun a =>
      let b := m-a
      (List.range (a*b+1)).all fun e => decide (ceiling t a b e)
  else true

private theorem checked : (List.range 10).all rows=true := by decide +kernel

private theorem numerical (t a b e : Nat) (many : 7≤t) (few : t≤9)
    (size : 49=a+b+5*t) (sorted : a≤b) (edgeFit : e≤a*b) : ceiling t a b e := by
  have row := List.all_eq_true.mp checked t (List.mem_range.mpr (by omega))
  unfold rows at row
  rw [ite_eq_left many,show 49-5*t=a+b by omega] at row
  have h := List.all_eq_true.mp row a (List.mem_range.mpr (by omega))
  rw [show a+b-a=b by omega] at h
  exact of_decide_eq_true (List.all_eq_true.mp h e (List.mem_range.mpr (by omega)))

private theorem cheaper (t d q : Nat) (small : d≤t) : credit t t q≤credit t d q := by
  obtain ⟨L,mem,value⟩ := reaches t t q
  have point (W : C13LateWindowSchedule.Window) :
      W.credit t t≤W.credit t d := by cases W <;> simp only [C13LateWindowSchedule.Window.credit] <;> omega
  have total (Ls : List C13LateWindowSchedule.Window) :
      (Ls.map (C13LateWindowSchedule.Window.credit t t)).sum≤
      (Ls.map (C13LateWindowSchedule.Window.credit t d)).sum := by
    induction Ls with
    | nil => rfl
    | cons W rest ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (point W) ih
  rw [value]
  apply (total L).trans
  unfold credit
  have check (xs : List Nat) (s x : Nat) (present : x∈xs) : x≤xs.foldl max s := by
    induction xs generalizing s with
    | nil => simp at present
    | cons y ys ih =>
      rcases List.mem_cons.mp present with rfl|h
      · have bound (ts : List Nat) (a : Nat) : a≤ts.foldl max a := by
          induction ts generalizing a with
          | nil => rfl
          | cons z tail ind => exact (Nat.le_max_left _ _).trans (ind _)
        exact (Nat.le_max_right s x).trans (bound ys _)
      exact ih _ h
  exact check _ _ _ (List.mem_map.mpr ⟨L,mem,rfl⟩)

private theorem order_positive (a b e : Nat) : 0<C13Order48PathOrders.order a b e := by
  unfold C13Order48PathOrders.order
  split
  · decide
  have floor (xs : List Nat) (s : Nat) : s≤xs.foldl max s := by
    induction xs generalizing s with
    | nil => rfl
    | cons x rest ih => exact (Nat.le_max_left s x).trans (ih _)
  exact (by decide : 0<1).trans_le (floor _ _)

noncomputable local instance {ι : Type} [Fintype ι] : Fintype (Option ι) :=
  C13PentagonPartitionBudget.optionFintype

theorem excludes {m t : Nat} (G : Graph 49) (F : Fin m ↪ Fin 49)
    (chain : Chain G m F (List.replicate t 5)) (many : 7≤t)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13) (dense : 392≤G.edgeCount)
    (part : Fin m→Bool) (c : Bool)
    (proper : ∀ x y,(relation (G.induced F F.injective)).Adj x y→part x≠part y)
    (sorted : (side part c).card≤(side part (!c)).card) : False := by
  classical
  let J := G.induced F F.injective
  let a := (side part c).card
  let b := (side part (!c)).card
  let q := C13Order48PathOrders.order a b J.edgeCount
  have size := C13TerminalCharges.Chain.size chain
  simp only [List.sum_replicate,Nat.nsmul_eq_mul] at size
  have few : t≤9 := by omega
  have positive : 0<m := by omega
  have sides : a+b=m := size_sum part c
  have product := oriented (relation J) part proper c
  rw [edge_count] at product
  change J.edgeCount+(∑ i∈side part c,(C13BipartiteDefects.defects (relation J) part c i).card)=a*b at product
  have upper := numerical t a b J.edgeCount many few (by omega) sorted (by omega)
  have ⟨path⟩ := C13Order48PathOrders.recruit J part c proper sorted positive
  have qFit : q≤m := by
    simpa using Fintype.card_le_of_injective path.vertex path.injective
  obtain ⟨P,apart,clean,whole⟩ := C13PentagonPartitionBudget.realize chain
  have partition := C13Order47PureLedger.actual_partition G P F short @apart clean whole
  have packed := C13PentagonTrianglePacking.cuts G P short avoid @apart
  have saved := C13LateWindowSchedule.pays G P F short avoid @apart clean path
    (order_positive a b J.edgeCount) (by omega : q≤49)
  have deltaFit : delta P≤t := Finset.sup_le fun S _ =>
    (Nat.sub_le _ _).trans (by simpa using Finset.card_le_univ S)
  have cheap := cheaper t (delta P) q deltaFit
  have contacts : (∑ i : Fin t,directed G (image (P i).vertices) (image F))=
      ∑ x : Fin m,∑ i : Fin t,(touches (P i) (F x)).card := by
    simp_rw [(order49Contacts% Erdos556External.C13PentagonTerminalContacts.count_on)]
    exact Finset.sum_comm
  rw [contacts] at partition
  change credit t (delta P) q+(∑ x : Fin m,∑ i : Fin t,(touches (P i) (F x)).card)≤2*(m*t) at saved
  change 2*J.edgeCount+10*t+general t+4*((a+b)*t)<784+2*credit t t q at upper
  rw [sides] at upper
  change 2*G.edgeCount≤2*J.edgeCount+10*t+_+_ at partition
  omega

#print axioms excludes
end Erdos556External.C13Order49ManyPentagons
