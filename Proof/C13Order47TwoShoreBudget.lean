module
public meta import Lean.PrivateName
import all C13Order47AttachmentSums
import all C13Order47OppositeCharge

/-! Christian Hissibini, private. Account for the two actual shores
of the pentagon pair. Low degree is charged to real missing edges. -/
namespace Erdos556External.C13Order47TwoShoreBudget

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation edge_count)
open C13BipartiteDefects (side sideList size_sum oriented defects)
open C13TerminalMarking (retained weak retained_card bills)
open C13Order46ShoreRoutes (marked_loss opposite_disjoint)
open C13RimCutContacts (count)
open C13Order47AttachmentSums
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "shoreRow47%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))

def auxLoss (b : Nat) : Nat := (b-5)/2
def minDegree (b k : Nat) : Nat :=
  if k=0 then auxLoss b+2 else max (auxLoss b+2) (b/2+1)
def lowLoss (b k : Nat) : Nat := b-minDegree b k+1

def rowCap (a p r k : Nat) : Nat :=
  if 6≤a-p then 4*r+(if k=0 then 2*max (a-r) 2 else max (a-r) 4)
  else if 5≤a-p then min (4*a) (4*r+2*((a-r)+1)) else 4*a

theorem shore {n m : Nat} (G : Graph n) (P Q : Rim G 5) (L : Fin m ↪ Fin n)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices))
    (pc : Disjoint (Set.range P.vertices) (Set.range L)) (qc : Disjoint (Set.range Q.vertices) (Set.range L))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (part : Fin m→Bool) (c : Bool) (proper : ∀ x y,(relation (G.induced L L.injective)).Adj x y→part x≠part y)
    (large : 5≤(side part (!c)).card) (k : Nat) (cut : k=0 ↔ count P Q=0) :
    ∃ p r : Nat,
      let a := (side part c).card
      let b := (side part (!c)).card
      r≤p ∧ p≤a ∧ p*(auxLoss b+1)+r*(lowLoss b k-(auxLoss b+1))≤
        a*b-(G.induced L L.injective).edgeCount ∧
      (∑ x∈side part c, (charge P L x+charge Q L x))≤rowCap a p r k := by
  classical
  let H := relation (G.induced L L.injective)
  let W := side part c
  let a := W.card
  let b := (side part (!c)).card
  let h := auxLoss b
  let floor := minDegree b k
  let A := retained H part c (b-h)
  let U := retained H part c floor
  let D := weak H part c (b-h)
  let E := weak H part c floor
  let p := D.card
  let r := E.card
  have eqh : h=(b-5)/2 := rfl
  change 5≤b at large
  have common : 2*h+5≤b := by omega
  have bottom : h+2≤floor := by unfold floor minDegree;split <;> omega
  have nested : floor≤b-h := by unfold floor minDegree;split <;> omega
  have ASub : A⊆W := Finset.filter_subset _ _
  have USub : U⊆W := Finset.filter_subset _ _
  have DSub : D⊆W := Finset.filter_subset _ _
  have ESub : E⊆D := by
    intro x hx
    obtain ⟨onSide,low⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨onSide,low.trans_le nested⟩
  have countA : A.card=a-p := retained_card H part c (b-h)
  have countU : U.card=a-r := retained_card H part c floor
  have qfit : r≤p := Finset.card_le_card ESub
  have pfit : p≤a := Finset.card_le_card DSub
  have losses (x : Fin m) (hx : x∈A) : (defects H part c x).card≤h := marked_loss H part c hx
  have degree (x : Fin m) (hx : x∈U) : floor≤H.degreeIn (sideList part (!c)) x := (Finset.mem_filter.mp hx).2
  let bill (x : Fin m) := (defects H part c x).card
  have lowD (x : Fin m) (hx : x∈D\E) : h+1≤bill x := by
    have dl : H.degreeIn (sideList part (!c)) x<b-h := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
    have total := (shoreRow47% Erdos556External.C13BipartiteDefects.row_total) H part c x
    change _+bill x=b at total
    omega
  have lowE (x : Fin m) (hx : x∈E) : b-floor+1≤bill x := by
    have dl : H.degreeIn (sideList part (!c)) x<floor := (Finset.mem_filter.mp hx).2
    have total := (shoreRow47% Erdos556External.C13BipartiteDefects.row_total) H part c x
    change _+bill x=b at total
    omega
  have debtD := Finset.sum_le_sum lowD
  have debtE := Finset.sum_le_sum lowE
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_sdiff_of_subset ESub] at debtD debtE
  have sumDE := Finset.sum_sdiff (s₁:=E) (s₂:=D) ESub (f:=bill)
  have paid := Finset.sum_le_sum_of_subset (f:=bill) DSub
  have ledger := oriented H part proper c
  change H.edgeCount+(∑ x∈W,bill x)=a*b at ledger
  have edges : H.edgeCount=(G.induced L L.injective).edgeCount := edge_count _
  rw [edges] at ledger
  have debit : p*(h+1)+r*(lowLoss b k-(h+1))≤a*b-(G.induced L L.injective).edgeCount := by
    change (p-r)*(h+1)≤_ at debtD
    change r*(b-floor+1)≤_ at debtE
    have identity : (p-r)*(h+1)+r*(b-floor+1)=p*(h+1)+r*(lowLoss b k-(h+1)) := by
      change _=p*(h+1)+r*(b-floor+1-(h+1))
      rw [Nat.mul_sub_right_distrib,Nat.mul_sub_left_distrib]
      have monoP := Nat.mul_le_mul_right (h+1) qfit
      have monoF := Nat.mul_le_mul_left r (show h+1≤b-floor+1 by omega)
      omega
    rw [←identity]
    omega
  refine ⟨p,r,qfit,pfit,debit,?_⟩
  let f := charge P L
  let g := charge Q L
  have fCap (x : Fin m) (_ : x∈U) : f x≤2 := cap G P L short pc x
  have gCap (x : Fin m) (_ : x∈U) : g x≤2 := cap G Q L short qc x
  have whole (x : Fin m) (_ : x∈W) : f x+g x≤4 := by
    have a := cap G P L short pc x
    have b := cap G Q L short qc x
    change f x≤2 at a
    change g x≤2 at b
    omega
  have simple := complement W (∅ : Finset (Fin m)) (Finset.empty_subset _) (fun x=>f x+g x) whole
  simp only [Finset.sum_empty,Finset.card_empty,Nat.sub_zero,Nat.zero_add] at simple
  have split := complement W U USub (fun x=>f x+g x) whole
  conv at split =>
    rhs
    lhs
    rw [Finset.sum_add_distrib]
  rw [countU] at split
  have diff : a-(a-r)=r := by omega
  rw [diff] at split
  have routes {x y : Fin m} (hx : x∈U) (hy : y∈U) (ne : x≠y)
      (j : Nat) (positive : 1≤j) (small : j≤4) (enough : j+2≤A.card) :
      Nonempty (H.SimplePath (2*(j+1)) x y) :=
    C13Order47AuxiliaryRoutes.even H part c A ASub h common losses (USub hx) (USub hy) ne
      (bottom.trans (degree x hx)) (bottom.trans (degree y hy)) j positive small enough
  change (∑ x∈W,(f x+g x))≤rowCap a p r k
  unfold rowCap
  by_cases six : 6≤a-p
  · rw [ite_eq_left six]
    have six' : 6≤A.card := by omega
    have both {x y : Fin m} (hx : x∈U) (hy : y∈U) (ne : x≠y) :
        C13TerminalPentagonAnchors.ReturnOptions H x y :=
      Or.inl ⟨routes hx hy ne 3 (by decide) (by decide) (by omega),
        routes hx hy ne 4 (by decide) (by decide) six'⟩
    have left := lone G P L short avoid pc U @both
    have right := lone G Q L short avoid qc U @both
    by_cases zero : k=0
    · rw [ite_eq_left zero]
      change (∑ x∈U,f x)≤max U.card 2 at left
      change (∑ x∈U,g x)≤max U.card 2 at right
      rw [countU] at left right
      omega
    rw [ite_eq_right zero]
    have nonzero : 0<count P Q := Nat.pos_of_ne_zero (fun eq=>zero (cut.mpr eq))
    have majority : b<2*floor := by
      unfold floor minDegree
      rw [ite_eq_right zero]
      have h := Nat.le_max_right (auxLoss b+2) (b/2+1)
      omega
    have exclude (x : Fin m) (hx : x∈U) (y : Fin m) (hy : y∈U) (ne : x≠y)
        (fx : 0<f x) (gy : 0<g y) : False := by
      exact one_bridge G P Q L apart pc qc avoid nonzero
        (C13Order47AuxiliaryRoutes.even_full H part c A ASub h floor common losses six' bottom majority
          (USub hx) (USub hy) ne (degree x hx) (degree y hy)) fx gy
    have together := joined U f g fCap gCap left right exclude
    rw [countU] at together
    omega
  rw [ite_eq_right six]
  by_cases five : 5≤a-p
  · rw [ite_eq_left five]
    have room : 5≤A.card := by omega
    have path8 {x y : Fin m} (hx : x∈U) (hy : y∈U) (ne : x≠y) :
        Nonempty (H.SimplePath 8 x y) := routes hx hy ne 3 (by decide) (by decide) room
    have left := eight G P L short avoid pc U @path8
    have right := eight G Q L short avoid qc U @path8
    change (∑ x∈U,f x)≤U.card+1 at left
    change (∑ x∈U,g x)≤U.card+1 at right
    rw [countU] at left right
    exact le_min simple (by omega)
  rw [ite_eq_right five]
  exact simple

#print axioms shore
end Erdos556External.C13Order47TwoShoreBudget

