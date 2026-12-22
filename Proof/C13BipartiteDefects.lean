module
import all RamseyC9.ShortCircumference
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Christian Hissibini, private. Count actual missing edges of a
bipartition by either orientation of the cross cut. -/
namespace Erdos556External.C13BipartiteDefects

open RamseyC9
open scoped BigOperators
set_option autoImplicit false

def sideList {n : Nat} (part : Fin n→Bool) (c : Bool) : List (Fin n) :=
  (List.finRange n).filter (fun i=>part i==c)

def side {n : Nat} (part : Fin n→Bool) (c : Bool) : Finset (Fin n) :=
  (sideList part c).toFinset

theorem member {n : Nat} (part : Fin n→Bool) (c : Bool) (x : Fin n) : x∈side part c ↔ part x=c := by
  simp [side,sideList]

private theorem nodup {n : Nat} (part : Fin n→Bool) (c : Bool) : (sideList part c).Nodup :=
  (List.nodup_finRange _).filter _

private theorem size {n : Nat} (part : Fin n→Bool) (c : Bool) : (side part c).card=(sideList part c).length :=
  List.toFinset_card_of_nodup (nodup part c)

private theorem part_perm {n : Nat} (part : Fin n→Bool) (c : Bool) :
    (sideList part c ++ sideList part (!c)).Perm (List.finRange n) := by
  have complement : (fun x=>part x==!c)=(fun x=>!(part x==c)) := by
    funext x
    cases c <;> cases part x <;> rfl
  unfold sideList
  rw [complement]
  exact List.filter_append_perm (fun x=>part x==c) (List.finRange n)

theorem size_sum {n : Nat} (part : Fin n→Bool) (c : Bool) : (side part c).card+(side part (!c)).card=n := by
  have eq := (part_perm part c).length_eq
  simpa only [size,List.length_append,List.length_finRange] using eq

theorem independent {n : Nat} (G : Graph n) (part : Fin n→Bool)
    (proper : ∀ i j,G.Adj i j → part i≠part j) (c : Bool) :
    ∀ i∈side part c,∀ j∈side part c,¬G.Adj i j := by
  intro i hi j hj e
  exact proper i j e (((member part c i).mp hi).trans ((member part c j).mp hj).symm)

noncomputable def defects {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool) (x : Fin n) :
    Finset (Fin n) := by
  classical
  exact (side part (!c)).filter (fun y=>¬G.Adj x y)

theorem defects_spec {n : Nat} {G : Graph n} {part : Fin n→Bool} {c : Bool} {x y : Fin n} :
    y∈defects G part c x ↔ y∈side part (!c) ∧ ¬G.Adj x y := by
  classical
  unfold defects
  exact Finset.mem_filter

private theorem row_total {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool) (x : Fin n) :
    G.degreeIn (sideList part (!c)) x+(defects G part c x).card=(side part (!c)).card := by
  classical
  let L := sideList part (!c)
  let p : Fin n→Bool := fun y=>decide (G.Adj x y)
  have both := List.length_eq_countP_add_countP p (l:=L)
  have right : (defects G part c x).card=L.countP (fun y=>!p y) := by
    have same : defects G part c x=(L.filter (fun y=>!p y)).toFinset := by
      ext y
      simp [defects_spec,side,L,p]
    rw [same,List.toFinset_card_of_nodup ((nodup part (!c)).filter _),←List.countP_eq_length_filter]
  rw [right,size]
  have inverse : (fun y=>decide (¬p y=true))=(fun y=>!p y) := by
    funext y
    cases p y <;> decide
  rw [inverse] at both
  exact both.symm

theorem oriented {n : Nat} (G : Graph n) (part : Fin n→Bool)
    (proper : ∀ i j,G.Adj i j → part i≠part j) (c : Bool) :
    G.edgeCount+(∑ x∈side part c,(defects G part c x).card)=(side part c).card*(side part (!c)).card := by
  classical
  have ed : G.edgeCount=∑ x∈side part c,G.degreeIn (sideList part (!c)) x := by
    rw [←G.edgeCountIn_finRange,←G.edgeCountIn_perm (part_perm part c),G.edgeCountIn_eq_cross_sum]
    · rw [side,List.sum_toFinset _ (nodup part c)]
    · intro x hx y hy e
      exact independent G part proper c x (List.mem_toFinset.mpr hx) y (List.mem_toFinset.mpr hy) e
    · intro x hx y hy e
      exact independent G part proper (!c) x (List.mem_toFinset.mpr hx) y (List.mem_toFinset.mpr hy) e
  rw [ed,←Finset.sum_add_distrib]
  simp_rw [row_total]
  rw [Finset.sum_const,Nat.nsmul_eq_mul]

theorem rectangle_debt {n : Nat} (G : Graph n) (part : Fin n→Bool)
    (proper : ∀ i j,G.Adj i j → part i≠part j) (c : Bool)
    (X Y : Finset (Fin n)) (withinX : X⊆side part c) (withinY : Y⊆side part (!c))
    (missing : ∀ x∈X,∀ y∈Y,¬G.Adj x y) :
    G.edgeCount+X.card*Y.card≤(side part c).card*(side part (!c)).card := by
  classical
  have each (x : Fin n) (hx : x∈X) : Y.card≤(defects G part c x).card :=
    Finset.card_le_card (fun y hy=>defects_spec.mpr ⟨withinY hy,missing x hx y hy⟩)
  have heard := Finset.sum_le_sum (s:=X) each
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at heard
  have any := Finset.sum_le_sum_of_subset (f:=fun x=>(defects G part c x).card) withinX
  have fixed := oriented G part proper c
  omega

#print axioms rectangle_debt

#print axioms oriented

end Erdos556External.C13BipartiteDefects
