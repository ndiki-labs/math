module
public meta import Lean.PrivateName
import all C13FiveLeastEvenReturns
import all C13Order45PureNumbers

/-! Christian Hissibini, private. Recruit paths from the terminal shore
with the larger saving and retain the actual vertex labels. -/
namespace Erdos556External.C13Order46ShoreRoutes

open C13BipartiteDefects (side sideList defects)
open C13TerminalMarking (retained weak retained_card)
open C13ShortMarkedPaths (Routes)
open C13Order44PureNumbers (gain)
open C13Order45PureNumbers (saving FiveAvailable)
open scoped BigOperators
set_option autoImplicit false

abbrev floor (s : Nat) := s-(s-4)/2

private theorem cohort {m : Nat} (H : RamseyC9.Graph m) (part : Fin m→Bool) (c : Bool)
    (enough : 4≤(side part (!c)).card) :
    let W := retained H part c (floor (side part (!c)).card)
    let Z := if 5≤W.card then W else ∅
    Z⊆side part c ∧ Z.card-1=gain W.card ∧ Routes H Z := by
  classical
  intro W Z
  by_cases big : 5≤W.card
  · have e : Z=W := ite_eq_left big
    rw [e]
    have subset : W⊆side part c := Finset.filter_subset _ _
    refine ⟨subset,by simp [gain,big],C13ShortMarkedPaths.paths H part c W subset big ?_⟩
    intro x hx
    have dx : floor (side part (!c)).card≤H.degreeIn (sideList part (!c)) x :=
      (Finset.mem_filter.mp hx).2
    unfold floor at dx
    omega
  have e : Z=∅ := ite_eq_right big
  rw [e]
  exact ⟨Finset.empty_subset _,by simp [gain,big],fun x hx=>(Finset.notMem_empty x hx).elim⟩

theorem select {m : Nat} (H : RamseyC9.Graph m) (part : Fin m→Bool) (c : Bool) (d : Nat)
    (small : 4≤(side part (!c)).card) (spend : (∑ x∈side part c,(defects H part c x).card)≤d) :
    ∃ W : Finset (Fin m),W⊆side part c ∧ Routes H W ∧
      W.card-1=saving (side part c).card (side part (!c)).card
        (weak H part c (floor (side part (!c)).card)).card d := by
  classical
  let a := (side part c).card
  let b := (side part (!c)).card
  let p := (weak H part c (floor b)).card
  let A := retained H part c (floor b)
  let Z := if 5≤A.card then A else ∅
  have count : A.card=a-p := retained_card H part c (floor b)
  obtain ⟨sub,equal,paths⟩ := cohort H part c small
  change Z⊆side part c at sub
  change Z.card-1=gain A.card at equal
  change Routes H Z at paths
  change ∃ W : Finset (Fin m),W⊆side part c ∧ Routes H W ∧ W.card-1=saving a b p d
  by_cases five : FiveAvailable a b d
  · by_cases better : gain (a-p)≤4
    · obtain ⟨W,contains,rows,Wpaths⟩ :=
        C13FiveLeastEvenReturns.paths H part c d five.1 spend five.2.1 five.2.2
      exact ⟨W,contains,Wpaths,by rw [rows,saving,ite_eq_left five,Nat.max_eq_right better]⟩
    exact ⟨Z,sub,paths,by rw [equal,count,saving,ite_eq_left five,Nat.max_eq_left (by omega : 4≤gain (a-p))]⟩
  exact ⟨Z,sub,paths,by rw [equal,count,saving,ite_eq_right five,Nat.max_zero]⟩

theorem opposite_disjoint {m : Nat} (part : Fin m→Bool) (c : Bool)
    {X Y : Finset (Fin m)} (xs : X⊆side part c) (ys : Y⊆side part (!c)) :
    Disjoint X Y := Finset.disjoint_left.mpr (by
  intro i hx hy
  have xSide := (C13BipartiteDefects.member part c i).mp (xs hx)
  have ySide := (C13BipartiteDefects.member part (!c) i).mp (ys hy)
  have bad := xSide.symm.trans ySide
  cases c <;> cases bad)

macro "shoreRow%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))

theorem marked_loss {m : Nat} (H : RamseyC9.Graph m) (part : Fin m→Bool) (c : Bool)
    {loss : Nat} {x : Fin m} (hx : x∈retained H part c ((side part (!c)).card-loss)) :
    (defects H part c x).card≤loss := by
  have degree : (side part (!c)).card-loss≤H.degreeIn (sideList part (!c)) x :=
    (Finset.mem_filter.mp hx).2
  have identity := (shoreRow% Erdos556External.C13BipartiteDefects.row_total) H part c x
  omega

theorem bounded_losses {m : Nat} (H : RamseyC9.Graph m) (part : Fin m→Bool) (c : Bool)
    {W : Finset (Fin m)} (inside : W⊆side part c) (enough : 5≤W.card)
    (loss : Nat) (room : 2*loss+4≤(side part (!c)).card)
    (bound : ∀ x∈W,(defects H part c x).card≤loss) : Routes H W := by
  refine C13ShortMarkedPaths.paths H part c W inside enough ?_
  intro x hx
  have r := (shoreRow% Erdos556External.C13BipartiteDefects.row_total) H part c x
  have l := bound x hx
  omega

#print axioms select
#print axioms bounded_losses
end Erdos556External.C13Order46ShoreRoutes
