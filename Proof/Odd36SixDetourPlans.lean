module
import Mathlib.Data.Finset.Basic
import all Odd39TripleFanOrders

/-! Each plan contains two overlapping quadruples and insertion orders
for all but at most two of their pairs. -/
namespace Erdos556External.Odd36SixDetourPlans

open Odd39TripleFanOrders
set_option autoImplicit false
set_option maxRecDepth 32768

private def quad (a b c d : Fin 7) (i : Fin 4) : Fin 7 :=
  if i=0 then a else if i=1 then b else if i=2 then c else d

structure Plan where
  left : Fin 4 → Fin 7
  right : Fin 4 → Fin 7
  overlap : Fin 7
  loss : Nat
  need : List (Fin 16)
  routes : List ((Fin 7 × Fin 7) × List (Option (Fin 7)))

def pick (P : Plan) (right : Bool) : Fin 4 → Fin 7 := if right then P.right else P.left

def lookupRoute (P : Plan) (a b : Fin 7) : Option (List (Option (Fin 7))) :=
  ((P.routes.find? fun r=>decide (r.1=(a,b)))).map Prod.snd

def residue (P : Plan) (right : Bool) : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun ij=>ij.1 < ij.2 ∧ (lookupRoute P (pick P right ij.1) (pick P right ij.2)).isNone

def allowed (P : Plan) (a b : Fin 7) : Option (Fin 7) → Option (Fin 7) → Prop
  | none, none => False
  | some x, none | none, some x => x=a ∨ x=b
  | some x, some y => x.val+1=y.val ∨ y.val+1=x.val ∨
      ∃ e : Fin 16,e∈P.need ∧ edge e=s(x,y)

private instance (P : Plan) (a b : Fin 7) (x y : Option (Fin 7)) :
    Decidable (allowed P a b x y) := by
  cases x <;> cases y <;> unfold allowed <;> infer_instance

def item (order : List (Option (Fin 7))) (i : Nat) : Option (Fin 7) := order[i]?.getD none

def OrderValid (P : Plan) (a b : Fin 7) (order : List (Option (Fin 7))) : Prop :=
  order.length=8 ∧ order.Nodup ∧ item order 0=some 0 ∧ item order 7=some 6 ∧
    ∀ i : Fin 7,allowed P a b (item order i.val) (item order (i.val+1))

private instance (P : Plan) (a b : Fin 7) (order : List (Option (Fin 7))) :
    Decidable (OrderValid P a b order) := by
  unfold OrderValid
  infer_instance

def AtWindow (P : Plan) (right : Bool) : Prop :=
  (∀ i : Fin 4,(pick P right i).val=0+i.val) ∨
  (∀ i : Fin 4,(pick P right i).val=3+i.val)

private instance (P : Plan) (right : Bool) : Decidable (AtWindow P right) := by
  unfold AtWindow
  infer_instance

def PairValid (P : Plan) (right : Bool) (i j : Fin 4) : Prop :=
  match lookupRoute P (pick P right i) (pick P right j) with
  | none => AtWindow P right
  | some order => OrderValid P (pick P right i) (pick P right j) order

instance (P : Plan) (right : Bool) (i j : Fin 4) : Decidable (PairValid P right i j) := by
  unfold PairValid
  split <;> infer_instance

def Valid (P : Plan) : Prop :=
  (∀ side : Bool, StrictMono (pick P side)) ∧
  ((Finset.univ.image P.left) ∪ (Finset.univ.image P.right) = Finset.univ) ∧
  ((Finset.univ.image P.left) ∩ (Finset.univ.image P.right) = {P.overlap}) ∧
  (∀ (side : Bool) (i j : Fin 4), i<j → PairValid P side i j) ∧
    (residue P false).card+(residue P true).card≤P.loss

instance (P : Plan) : Decidable (Valid P) := by
  unfold Valid StrictMono
  infer_instance

private def catalog : List Plan := [
  ⟨(quad 0 1 2 3), (quad 2 4 5 6), 2, 1, [7, 13],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 2), [some 0, none, some 2, some 1, some 4, some 3, some 5, some 6]),
    ((0, 3), [some 0, none, some 3, some 2, some 1, some 4, some 5, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((2, 4), [some 0, some 1, some 2, none, some 4, some 3, some 5, some 6]),
    ((2, 5), [some 0, some 1, some 4, some 3, some 2, none, some 5, some 6]),
    ((2, 6), [some 0, some 1, some 4, some 5, some 3, some 2, none, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((4, 6), [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 2 4), (quad 3 4 5 6), 4, 1, [6, 11],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 2), [some 0, none, some 2, some 1, some 3, some 4, some 5, some 6]),
    ((0, 4), [some 0, none, some 4, some 3, some 1, some 2, some 5, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 4), [some 0, some 1, none, some 4, some 3, some 2, some 5, some 6]),
    ((2, 4), [some 0, some 1, some 3, some 2, none, some 4, some 5, some 6]),
    ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]),
    ((3, 6), [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((4, 6), [some 0, some 1, some 3, some 2, some 5, some 4, none, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 2 3), (quad 3 4 5 6), 3, 4, [10],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 3), [some 0, some 1, none, some 3, some 2, some 4, some 5, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]),
    ((3, 5), [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 3 4), (quad 2 3 5 6), 3, 0, [1, 8, 15],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 3), [some 0, none, some 3, some 2, some 1, some 5, some 4, some 6]),
    ((0, 4), [some 0, none, some 4, some 3, some 2, some 1, some 5, some 6]),
    ((1, 3), [some 0, some 2, some 1, none, some 3, some 4, some 5, some 6]),
    ((1, 4), [some 0, some 2, some 3, some 4, none, some 1, some 5, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((2, 5), [some 0, some 1, some 5, none, some 2, some 3, some 4, some 6]),
    ((2, 6), [some 0, some 1, some 5, some 4, some 3, some 2, none, some 6]),
    ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]),
    ((3, 5), [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]),
    ((3, 6), [some 0, some 2, some 1, some 5, some 4, some 3, none, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 2 3 4), (quad 1 4 5 6), 4, 0, [4, 8, 12, 14],
   [((0, 2), [some 0, none, some 2, some 1, some 5, some 4, some 3, some 6]),
    ((0, 3), [some 0, none, some 3, some 4, some 5, some 1, some 2, some 6]),
    ((0, 4), [some 0, none, some 4, some 3, some 2, some 1, some 5, some 6]),
    ((1, 4), [some 0, some 5, some 4, none, some 1, some 2, some 3, some 6]),
    ((1, 5), [some 0, some 1, none, some 5, some 4, some 3, some 2, some 6]),
    ((1, 6), [some 0, some 5, some 4, some 3, some 2, some 1, none, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((2, 4), [some 0, some 1, some 5, some 4, none, some 2, some 3, some 6]),
    ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((4, 6), [some 0, some 5, some 1, some 2, some 3, some 4, none, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 2 3), (quad 2 4 5 6), 2, 0, [6, 10, 13],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 2), [some 0, none, some 2, some 1, some 3, some 4, some 5, some 6]),
    ((0, 3), [some 0, none, some 3, some 1, some 2, some 4, some 5, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 3), [some 0, some 1, none, some 3, some 2, some 4, some 5, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((2, 4), [some 0, some 1, some 2, none, some 4, some 3, some 5, some 6]),
    ((2, 5), [some 0, some 1, some 3, some 4, some 2, none, some 5, some 6]),
    ((2, 6), [some 0, some 1, some 3, some 5, some 4, some 2, none, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((4, 6), [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 4 5), (quad 2 3 5 6), 5, 0, [2, 3, 8, 9],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 4), [some 0, none, some 4, some 3, some 2, some 1, some 5, some 6]),
    ((0, 5), [some 0, none, some 5, some 4, some 3, some 2, some 1, some 6]),
    ((1, 4), [some 0, some 3, some 2, some 1, none, some 4, some 5, some 6]),
    ((1, 5), [some 0, some 4, some 3, some 2, some 1, none, some 5, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((2, 5), [some 0, some 3, some 4, some 5, none, some 2, some 1, some 6]),
    ((2, 6), [some 0, some 1, some 5, some 4, some 3, some 2, none, some 6]),
    ((3, 5), [some 0, some 4, some 5, none, some 3, some 2, some 1, some 6]),
    ((3, 6), [some 0, some 4, some 5, some 1, some 2, some 3, none, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 2 5), (quad 1 3 4 6), 1, 0, [1, 6, 11, 12],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 2), [some 0, none, some 2, some 1, some 3, some 4, some 5, some 6]),
    ((0, 5), [some 0, none, some 5, some 4, some 3, some 1, some 2, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 3), [some 0, some 2, some 1, none, some 3, some 4, some 5, some 6]),
    ((1, 4), [some 0, some 1, none, some 4, some 3, some 2, some 5, some 6]),
    ((1, 5), [some 0, some 1, none, some 5, some 4, some 3, some 2, some 6]),
    ((1, 6), [some 0, some 2, some 5, some 4, some 3, some 1, none, some 6]),
    ((2, 5), [some 0, some 1, some 3, some 4, some 5, none, some 2, some 6]),
    ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]),
    ((3, 6), [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]),
    ((4, 6), [some 0, some 1, some 3, some 2, some 5, some 4, none, some 6])]⟩,
  ⟨(quad 0 1 2 5), (quad 3 4 5 6), 5, 2, [6, 12, 15],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 2), [some 0, none, some 2, some 1, some 3, some 4, some 5, some 6]),
    ((0, 5), [some 0, none, some 5, some 4, some 3, some 1, some 2, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 5), [some 0, some 1, none, some 5, some 4, some 3, some 2, some 6]),
    ((2, 5), [some 0, some 1, some 3, some 4, some 5, none, some 2, some 6]),
    ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]),
    ((3, 5), [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 2 3), (quad 3 4 5 6), 3, 2, [9, 11, 15],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 3), [some 0, none, some 3, some 4, some 5, some 2, some 1, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 3), [some 0, some 1, none, some 3, some 2, some 5, some 4, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]),
    ((3, 5), [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]),
    ((3, 6), [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 2 3), (quad 3 4 5 6), 3, 0, [7, 10, 13],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 2), [some 0, none, some 2, some 1, some 4, some 3, some 5, some 6]),
    ((0, 3), [some 0, none, some 3, some 2, some 1, some 4, some 5, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 3), [some 0, some 1, none, some 3, some 2, some 4, some 5, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]),
    ((3, 5), [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]),
    ((3, 6), [some 0, some 1, some 2, some 4, some 5, some 3, none, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((4, 6), [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 2 3), (quad 2 4 5 6), 2, 2, [4, 6, 13, 14],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 2), [some 0, none, some 2, some 1, some 3, some 4, some 5, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((2, 4), [some 0, some 1, some 2, none, some 4, some 3, some 5, some 6]),
    ((2, 5), [some 0, some 1, some 2, none, some 5, some 4, some 3, some 6]),
    ((2, 6), [some 0, some 5, some 4, some 3, some 1, some 2, none, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((4, 6), [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 2 3), (quad 3 4 5 6), 3, 2, [1, 4, 7],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 3), [some 0, none, some 3, some 2, some 1, some 4, some 5, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 3), [some 0, some 2, some 1, none, some 3, some 4, some 5, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]),
    ((3, 5), [some 0, some 2, some 1, some 4, some 3, none, some 5, some 6]),
    ((3, 6), [some 0, some 5, some 4, some 1, some 2, some 3, none, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 2 3), (quad 1 4 5 6), 1, 2, [1, 4, 12, 13],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 3), [some 0, some 2, some 1, none, some 3, some 4, some 5, some 6]),
    ((1, 4), [some 0, some 2, some 1, none, some 4, some 3, some 5, some 6]),
    ((1, 5), [some 0, some 1, none, some 5, some 4, some 3, some 2, some 6]),
    ((1, 6), [some 0, some 5, some 4, some 3, some 2, some 1, none, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((4, 6), [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 4 5), (quad 2 3 5 6), 5, 0, [6, 11, 15],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 4), [some 0, none, some 4, some 3, some 1, some 2, some 5, some 6]),
    ((0, 5), [some 0, none, some 5, some 2, some 1, some 3, some 4, some 6]),
    ((1, 4), [some 0, some 1, none, some 4, some 3, some 2, some 5, some 6]),
    ((1, 5), [some 0, some 1, none, some 5, some 2, some 3, some 4, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((2, 5), [some 0, some 1, some 3, some 2, none, some 5, some 4, some 6]),
    ((2, 6), [some 0, some 1, some 3, some 4, some 5, some 2, none, some 6]),
    ((3, 5), [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]),
    ((3, 6), [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 2 3), (quad 3 4 5 6), 3, 3, [1, 6, 13],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 2), [some 0, none, some 2, some 1, some 3, some 4, some 5, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 3), [some 0, some 2, some 1, none, some 3, some 4, some 5, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((4, 6), [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 2 3), (quad 1 4 5 6), 1, 0, [4, 7, 12, 13],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 2), [some 0, none, some 2, some 1, some 4, some 3, some 5, some 6]),
    ((0, 3), [some 0, none, some 3, some 2, some 1, some 4, some 5, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 3), [some 0, some 5, some 4, some 3, none, some 1, some 2, some 6]),
    ((1, 4), [some 0, some 1, none, some 4, some 5, some 3, some 2, some 6]),
    ((1, 5), [some 0, some 1, none, some 5, some 4, some 3, some 2, some 6]),
    ((1, 6), [some 0, some 5, some 4, some 3, some 2, some 1, none, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((4, 6), [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩
]

def incidents (v : Fin 7) (e : Fin 16) : Bool :=
  decide ((code e.val).1=v ∨ (code e.val).2=v)

def holes (M : Finset (Fin 16)) (v : Fin 7) : Nat :=
  (M.filter fun e=>incidents v e).card

def oddTriangle : Finset (Fin 16) := {6,8,13}

private def enumerate (n : Nat) : List (Fin 16) → List (List (Fin 16))
  | [] => if n=0 then [[]] else []
  | e::rest => if n=0 then [[]] else
    enumerate n rest ++ (enumerate (n-1) rest).map (e::·)

private theorem enumerate_covers (n : Nat) (edges : List (Fin 16)) (M : Finset (Fin 16))
    (exactSize : M.card=n) (available : ∀ e∈M,e∈edges) :
    ∃ row∈enumerate n edges,row.toFinset=M := by
  induction edges generalizing n M with
  | nil =>
    have empty : M=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun e h=>by simpa using available e h)
    subst M
    have zero : n=0 := exactSize.symm
    subst n
    exact ⟨[],by decide,rfl⟩
  | cons e rest ih =>
    cases n with
    | zero => exact ⟨[],by simp [enumerate],(Finset.card_eq_zero.mp exactSize).symm⟩
    | succ n =>
      by_cases hit : e∈M
      · obtain ⟨row,member,exactRow⟩ := ih n (M.erase e)
          (by rw [Finset.card_erase_of_mem hit,exactSize];omega)
          (fun x h=>(List.mem_cons.mp (available x (Finset.mem_of_mem_erase h))).resolve_left
            (Finset.mem_erase.mp h).1)
        refine ⟨e::row,?_,?_⟩
        · rw [enumerate,if_neg (Nat.succ_ne_zero _)]
          exact List.mem_append_right _ (List.mem_map.mpr ⟨row,by simpa using member,rfl⟩)
        rw [List.toFinset_cons,exactRow,Finset.insert_erase hit]
      obtain ⟨row,member,exactRow⟩ := ih (n+1) M exactSize
        (fun x h=>(List.mem_cons.mp (available x h)).resolve_left (fun same=>hit (same ▸ h)))
      refine ⟨row,?_,exactRow⟩
      rw [enumerate,if_neg (Nat.succ_ne_zero _)]
      exact List.mem_append_left _ member

private def edges : List (Fin 16) := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

private theorem allEdges (e : Fin 16) (nonzero : e≠0) : e∈edges := by
  have cases : e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 ∨ e=6 ∨ e=7 ∨ e=8 ∨ e=9 ∨ e=10 ∨ e=11 ∨ e=12 ∨ e=13 ∨ e=14 ∨ e=15 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def budget (M : Finset (Fin 16)) (D : Plan) : Prop :=
  D.loss+7 ≤ 2*M.card+holes M D.overlap

private instance (M : Finset (Fin 16)) (D : Plan) : Decidable (budget M D) := by
  unfold budget
  infer_instance

private def wins (row : List (Fin 16)) (D : Plan) : Bool :=
  (!(D.need.any fun e=>row.contains e)) && decide (budget row.toFinset D)

private def checked (n : Nat) : Bool :=
  (enumerate n edges).all fun row=>
    decide (12<2*n+holes row.toFinset 3 ∨ row.toFinset=oddTriangle) || catalog.any (wins row)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem checks : checked 3=true ∧ checked 4=true ∧ checked 5=true ∧ checked 6=true := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem choose (M : Finset (Fin 16)) (nonzero : 0∉M) (lo : 3≤M.card) (hi : M.card≤6)
    (center : 2*M.card+holes M 3≤12) (different : M≠oddTriangle) :
    ∃ D : Plan,Valid D ∧ (∀ e∈D.need,e∉M) ∧ budget M D := by
  obtain ⟨row,member,eq⟩ := enumerate_covers M.card edges M rfl
    (fun e inM=>allEdges e (fun same=>nonzero (same ▸ inM)))
  have options : M.card=3 ∨ M.card=4 ∨ M.card=5 ∨ M.card=6 := by omega
  have h : checked M.card=true := by
    rcases options with eq|eq|eq|eq
    · simpa only [eq] using checks.1
    · simpa only [eq] using checks.2.1
    · simpa only [eq] using checks.2.2.1
    simpa only [eq] using checks.2.2.2
  have found := List.all_eq_true.mp h row member
  simp only [eq,Bool.or_eq_true,decide_eq_true_eq] at found
  rcases found with (tooLarge|same)|yes
  · omega
  · exact (different same).elim
  obtain ⟨D,inCat,both⟩ := List.any_eq_true.mp yes
  have audit : (catalog.all fun P=>decide (Valid P))=true := by decide +kernel
  obtain ⟨free,pay⟩ := Bool.and_eq_true_iff.mp both
  refine ⟨D,of_decide_eq_true (List.all_eq_true.mp audit D inCat),?_,?_⟩
  · intro e listed inside
    have rowMem : e∈row := by simpa [←eq] using inside
    simp at free
    exact free e listed rowMem
  exact eq ▸ of_decide_eq_true pay

#print axioms choose
end Erdos556External.Odd36SixDetourPlans
