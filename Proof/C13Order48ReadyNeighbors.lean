module
public meta import Lean.PrivateName
import all C13DefectPacking
import all C13LateTwoWindowLedger

/-! Christian Hissibini, private. Count disjoint missing entries at a
terminal vertex and at its actual neighbours. -/
namespace Erdos556External.C13Order48ReadyNeighbors

open RamseyC9 C13BipartiteDefects C13BipartiteThreePath
open scoped BigOperators
set_option autoImplicit false

macro "order48Defects%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13DefectPacking name.getId))
macro "order48Row%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))

theorem star_paid {m : Nat} (H : Graph m) (part : Fin m→Bool) (c : Bool) (x : Fin m)
    (hx : x∈side part c) (B : Finset (Fin m)) (neighborsOnly : B⊆neighbors H part c x)
    (d : Nat) (bill : (∑ v∈side part c,(defects H part c v).card)≤d) :
    (defects H part c x).card+(∑ y∈B,(defects H part (!c) y).card)≤d := by
  classical
  let rows := (order48Defects% Erdos556External.C13DefectPacking.missingPairs) H {x} (side part (!c))
  let cols := (order48Defects% Erdos556External.C13DefectPacking.missingPairs) H (side part c) B
  let everything := (order48Defects% Erdos556External.C13DefectPacking.missingPairs) H
    (side part c) (side part (!c))
  have apart : Disjoint rows cols := Finset.disjoint_left.mpr (by
    rintro ⟨i,j⟩ hi hj
    obtain ⟨iEq,_,nonedge⟩ := (order48Defects% Erdos556External.C13DefectPacking.pair_spec).mp hi
    obtain ⟨_,bj,_⟩ := (order48Defects% Erdos556External.C13DefectPacking.pair_spec).mp hj
    have eq : i=x := Finset.mem_singleton.mp iEq
    subst i
    exact nonedge (neighbors_spec.mp (neighborsOnly bj)).2)
  have sub : rows∪cols⊆everything := by
    rintro ⟨i,j⟩ h
    apply (order48Defects% Erdos556External.C13DefectPacking.pair_spec).mpr
    rcases Finset.mem_union.mp h with row|col
    · obtain ⟨eq,side,missing⟩ := (order48Defects% Erdos556External.C13DefectPacking.pair_spec).mp row
      exact ⟨(Finset.mem_singleton.mp eq).symm ▸ hx,side,missing⟩
    obtain ⟨hi,hj,missing⟩ := (order48Defects% Erdos556External.C13DefectPacking.pair_spec).mp col
    exact ⟨hi,(neighbors_spec.mp (neighborsOnly hj)).1,missing⟩
  have cost := Finset.card_le_card sub
  have a : rows.card=(defects H part c x).card := by
    unfold rows
    rw [(order48Defects% Erdos556External.C13DefectPacking.count_rows),Finset.sum_singleton]
  have b : cols.card=∑ y∈B,(defects H part (!c) y).card :=
    (order48Defects% Erdos556External.C13DefectPacking.count_columns) H part c B
  have all : everything.card=∑ v∈side part c,(defects H part c v).card :=
    (order48Defects% Erdos556External.C13DefectPacking.count_rows) H part c _
  rw [Finset.card_union_of_disjoint apart,a,b,all] at cost
  exact cost.trans bill

private theorem neighbors_after_filter {m : Nat} (H : Graph m) (part : Fin m→Bool) (c : Bool)
    (x : Fin m) (hx : x∈side part c) (d : Nat)
    (bill : (∑ v∈side part c,(defects H part c v).card)≤d)
    (T : Finset (Fin m)) (k : Nat)
    (paid : ∀ y∈neighbors H part c x,y∉T → k≤(defects H part (!c) y).card) :
    (side part (!c)).card-H.degreeIn (sideList part (!c)) x+
      k*(H.degreeIn (sideList part (!c)) x-(T∩neighbors H part c x).card)≤d := by
  classical
  let A := neighbors H part c x
  let B := A\T
  have layout : B.card+(T∩A).card=A.card := by
    have cover : B∪(T∩A)=A := by
      ext y
      by_cases h : y∈T <;> simp [B,h]
    have apart : Disjoint B (T∩A) := Finset.disjoint_left.mpr
      (fun _ hy hz=>(Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hz).1)
    rw [←Finset.card_union_of_disjoint apart,cover]
  have xy : A.card=H.degreeIn (sideList part (!c)) x := neighbors_card H part c x
  have row := (order48Row% Erdos556External.C13BipartiteDefects.row_total) H part c x
  have budget := star_paid H part c x hx B Finset.sdiff_subset d bill
  have costs := Finset.sum_le_sum (s:=B) (fun y hy=>
    paid y (Finset.mem_sdiff.mp hy).1 (Finset.mem_sdiff.mp hy).2)
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at costs
  have count : B.card=H.degreeIn (sideList part (!c)) x-(T∩A).card := by omega
  have rowEq : (side part (!c)).card-H.degreeIn (sideList part (!c)) x=(defects H part c x).card := by omega
  rw [rowEq,←count,Nat.mul_comm k B.card]
  omega

noncomputable def usable {m : Nat} (H : Graph m) (part : Fin m→Bool) (c : Bool) : Finset (Fin m) :=
  C13TerminalMarking.retained H part c 9

noncomputable def auxilia {m : Nat} (H : Graph m) (part : Fin m→Bool) (c : Bool) : Finset (Fin m) :=
  (side part c).filter (fun x=>(defects H part c x).card≤3)

theorem usable_two {m : Nat} (H : Graph m) (part : Fin m→Bool) (c : Bool)
    (largeA : 17≤(side part c).card) (largeB : 17≤(side part (!c)).card)
    (bill : (∑ v∈side part c,(defects H part c v).card)≤30)
    {x : Fin m} (hx : x∈side part c) (degree : 3≤H.degreeIn (sideList part (!c)) x) :
    2≤(usable H part (!c)∩neighbors H part c x).card := by
  have low (y : Fin m) (hy : y∈neighbors H part c x) (bad : y∉usable H part (!c)) :
      9≤(defects H part (!c) y).card := by
    have dy : H.degreeIn (sideList part c) y<9 := by
      by_contra! big
      exact bad (Finset.mem_filter.mpr ⟨(neighbors_spec.mp hy).1,by simpa only [Bool.not_not] using big⟩)
    have row := (order48Row% Erdos556External.C13BipartiteDefects.row_total) H part (!c) y
    rw [Bool.not_not] at row
    omega
  have spent := neighbors_after_filter H part c x hx 30 bill (usable H part (!c)) 9 low
  omega

theorem auxilia_four {m : Nat} (H : Graph m) (part : Fin m→Bool) (c : Bool)
    (largeB : 17≤(side part (!c)).card)
    (bill : (∑ v∈side part c,(defects H part c v).card)≤30)
    {x : Fin m} (hx : x∈usable H part c) :
    4≤(auxilia H part (!c)∩neighbors H part c x).card := by
  have low (y : Fin m) (hy : y∈neighbors H part c x) (bad : y∉auxilia H part (!c)) :
      4≤(defects H part (!c) y).card := by
    by_contra! h
    exact bad (Finset.mem_filter.mpr ⟨(neighbors_spec.mp hy).1,by omega⟩)
  obtain ⟨hx,d⟩ := Finset.mem_filter.mp hx
  have spent := neighbors_after_filter H part c x hx 30 bill (auxilia H part (!c)) 4 low
  omega

theorem auxilia_count {m : Nat} (H : Graph m) (part : Fin m→Bool) (c : Bool)
    (bill : (∑ v∈side part c,(defects H part c v).card)≤30) :
    (side part c).card≤(auxilia H part c).card+7 := by
  classical
  let A := auxilia H part c
  let B := side part c\A
  have bSub : B⊆side part c := Finset.sdiff_subset
  have rate (x : Fin m) (hx : x∈B) : 4≤(defects H part c x).card := by
    obtain ⟨hs,none⟩ := Finset.mem_sdiff.mp hx
    by_contra! h
    exact none (Finset.mem_filter.mpr ⟨hs,by omega⟩)
  have spent := (Finset.sum_le_sum (s:=B) rate).trans
    ((Finset.sum_le_sum_of_subset bSub).trans bill)
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at spent
  have all := Finset.card_sdiff_add_card_eq_card (show A⊆side part c from Finset.filter_subset _ _)
  change B.card+A.card=(side part c).card at all
  change _≤A.card+7
  omega

#print axioms star_paid
#print axioms usable_two
#print axioms auxilia_four
#print axioms auxilia_count
end Erdos556External.C13Order48ReadyNeighbors

