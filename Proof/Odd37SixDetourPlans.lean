module
import all Odd39TripleFanOrders

/-! Each plan contains two overlapping quadruples and insertion orders
for all but at most two of their pairs. -/
namespace Erdos556External.Odd37SixDetourPlans

open Odd39TripleFanOrders
set_option autoImplicit false
set_option maxRecDepth 32768

private def quad (a b c d : Fin 7) (i : Fin 4) : Fin 7 :=
  if i=0 then a else if i=1 then b else if i=2 then c else d

structure Plan where
  left : Fin 4 → Fin 7
  right : Fin 4 → Fin 7
  overlap : Fin 7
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
    (residue P false).card+(residue P true).card≤2

instance (P : Plan) : Decidable (Valid P) := by
  unfold Valid StrictMono
  infer_instance

private def strict : List Plan := [
  ⟨(quad 0 3 4 5), (quad 1 2 5 6), 5, [4, 8, 15],
   [((0, 3), [some 0, none, some 3, some 2, some 1, some 5, some 4, some 6]),
    ((0, 4), [some 0, none, some 4, some 3, some 2, some 1, some 5, some 6]),
    ((0, 5), [some 0, none, some 5, some 1, some 2, some 3, some 4, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 5), [some 0, some 5, none, some 1, some 2, some 3, some 4, some 6]),
    ((1, 6), [some 0, some 5, some 4, some 3, some 2, some 1, none, some 6]),
    ((2, 5), [some 0, some 1, some 5, none, some 2, some 3, some 4, some 6]),
    ((2, 6), [some 0, some 1, some 5, some 4, some 3, some 2, none, some 6]),
    ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]),
    ((3, 5), [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 2 3), (quad 3 4 5 6), 3, [6, 10, 13],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 2), [some 0, none, some 2, some 1, some 3, some 4, some 5, some 6]),
    ((0, 3), [some 0, none, some 3, some 1, some 2, some 4, some 5, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 3), [some 0, some 1, none, some 3, some 2, some 4, some 5, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]),
    ((3, 5), [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]),
    ((3, 6), [some 0, some 1, some 2, some 4, some 5, some 3, none, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((4, 6), [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 3 4), (quad 1 2 5 6), 1, [1, 7, 8],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 3), [some 0, none, some 3, some 2, some 1, some 4, some 5, some 6]),
    ((0, 4), [some 0, none, some 4, some 3, some 2, some 1, some 5, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 3), [some 0, some 2, some 1, none, some 3, some 4, some 5, some 6]),
    ((1, 4), [some 0, some 2, some 3, some 4, none, some 1, some 5, some 6]),
    ((1, 5), [some 0, some 2, some 3, some 4, some 1, none, some 5, some 6]),
    ((1, 6), [some 0, some 2, some 3, some 4, some 5, some 1, none, some 6]),
    ((2, 5), [some 0, some 1, some 4, some 3, some 2, none, some 5, some 6]),
    ((2, 6), [some 0, some 1, some 5, some 4, some 3, some 2, none, some 6]),
    ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 2 5), (quad 2 3 4 6), 2, [6, 11, 12],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 2), [some 0, none, some 2, some 1, some 3, some 4, some 5, some 6]),
    ((0, 5), [some 0, none, some 5, some 4, some 3, some 1, some 2, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 5), [some 0, some 1, none, some 5, some 4, some 3, some 2, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((2, 4), [some 0, some 1, some 3, some 2, none, some 4, some 5, some 6]),
    ((2, 5), [some 0, some 1, some 3, some 4, some 5, none, some 2, some 6]),
    ((2, 6), [some 0, some 1, some 3, some 4, some 5, some 2, none, some 6]),
    ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]),
    ((3, 6), [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]),
    ((4, 6), [some 0, some 1, some 3, some 2, some 5, some 4, none, some 6])]⟩,
  ⟨(quad 0 1 3 4), (quad 2 4 5 6), 4, [7, 10, 13],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 3), [some 0, none, some 3, some 2, some 1, some 4, some 5, some 6]),
    ((0, 4), [some 0, none, some 4, some 1, some 2, some 3, some 5, some 6]),
    ((1, 3), [some 0, some 1, none, some 3, some 2, some 4, some 5, some 6]),
    ((1, 4), [some 0, some 1, none, some 4, some 2, some 3, some 5, some 6]),
    ((2, 4), [some 0, some 1, some 2, none, some 4, some 3, some 5, some 6]),
    ((2, 5), [some 0, some 1, some 4, some 3, some 2, none, some 5, some 6]),
    ((2, 6), [some 0, some 1, some 4, some 5, some 3, some 2, none, some 6]),
    ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((4, 6), [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 2 3), (quad 3 4 5 6), 3, [9, 11, 13, 15],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 3), [some 0, none, some 3, some 4, some 5, some 2, some 1, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 3), [some 0, some 1, none, some 3, some 2, some 5, some 4, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]),
    ((3, 5), [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]),
    ((3, 6), [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((4, 6), [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 2 3), (quad 3 4 5 6), 3, [4, 6, 7, 10],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 2), [some 0, none, some 2, some 1, some 3, some 4, some 5, some 6]),
    ((0, 3), [some 0, none, some 3, some 2, some 1, some 4, some 5, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 3), [some 0, some 1, none, some 3, some 2, some 4, some 5, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]),
    ((3, 5), [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]),
    ((3, 6), [some 0, some 5, some 4, some 1, some 2, some 3, none, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 2 3), (quad 1 4 5 6), 1, [4, 7, 12, 13],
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
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 2 3), (quad 2 4 5 6), 2, [8, 10, 13, 14],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 2), [some 0, none, some 2, some 1, some 5, some 4, some 3, some 6]),
    ((0, 3), [some 0, none, some 3, some 4, some 2, some 1, some 5, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 3), [some 0, some 1, none, some 3, some 2, some 4, some 5, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((2, 4), [some 0, some 1, some 5, some 4, none, some 2, some 3, some 6]),
    ((2, 5), [some 0, some 1, some 2, none, some 5, some 4, some 3, some 6]),
    ((2, 6), [some 0, some 1, some 5, some 4, some 3, some 2, none, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((4, 6), [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩
]

private def general : List Plan := [
  ⟨(quad 0 1 2 3), (quad 2 4 5 6), 2, [7, 13],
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
  ⟨(quad 0 1 2 4), (quad 3 4 5 6), 4, [6, 11],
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
  ⟨(quad 0 3 4 5), (quad 1 2 5 6), 5, [4, 8, 15],
   [((0, 3), [some 0, none, some 3, some 2, some 1, some 5, some 4, some 6]),
    ((0, 4), [some 0, none, some 4, some 3, some 2, some 1, some 5, some 6]),
    ((0, 5), [some 0, none, some 5, some 1, some 2, some 3, some 4, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 5), [some 0, some 5, none, some 1, some 2, some 3, some 4, some 6]),
    ((1, 6), [some 0, some 5, some 4, some 3, some 2, some 1, none, some 6]),
    ((2, 5), [some 0, some 1, some 5, none, some 2, some 3, some 4, some 6]),
    ((2, 6), [some 0, some 1, some 5, some 4, some 3, some 2, none, some 6]),
    ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]),
    ((3, 5), [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 2 3), (quad 1 4 5 6), 1, [2, 8, 10, 14],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 2), [some 0, none, some 2, some 1, some 5, some 4, some 3, some 6]),
    ((0, 3), [some 0, none, some 3, some 4, some 2, some 1, some 5, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 3), [some 0, some 1, none, some 3, some 2, some 4, some 5, some 6]),
    ((1, 4), [some 0, some 3, some 2, some 1, none, some 4, some 5, some 6]),
    ((1, 5), [some 0, some 1, none, some 5, some 4, some 2, some 3, some 6]),
    ((1, 6), [some 0, some 3, some 2, some 4, some 5, some 1, none, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((4, 6), [some 0, some 3, some 2, some 1, some 5, some 4, none, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 2 3), (quad 3 4 5 6), 3, [9, 10, 13],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 3), [some 0, none, some 3, some 5, some 4, some 2, some 1, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 3), [some 0, some 1, none, some 3, some 2, some 4, some 5, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]),
    ((3, 5), [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]),
    ((3, 6), [some 0, some 1, some 2, some 4, some 5, some 3, none, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((4, 6), [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 4 5), (quad 1 2 3 6), 1, [1, 8, 9],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 4), [some 0, none, some 4, some 3, some 2, some 1, some 5, some 6]),
    ((0, 5), [some 0, none, some 5, some 4, some 3, some 2, some 1, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 3), [some 0, some 2, some 1, none, some 3, some 4, some 5, some 6]),
    ((1, 4), [some 0, some 2, some 3, some 4, none, some 1, some 5, some 6]),
    ((1, 5), [some 0, some 2, some 3, some 4, some 5, none, some 1, some 6]),
    ((1, 6), [some 0, some 2, some 3, some 4, some 5, some 1, none, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((2, 6), [some 0, some 1, some 5, some 4, some 3, some 2, none, some 6]),
    ((3, 6), [some 0, some 2, some 1, some 5, some 4, some 3, none, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6])]⟩,
  ⟨(quad 0 1 2 3), (quad 3 4 5 6), 3, [4, 7, 10],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 3), [some 0, none, some 3, some 2, some 1, some 4, some 5, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 3), [some 0, some 1, none, some 3, some 2, some 4, some 5, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]),
    ((3, 5), [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]),
    ((3, 6), [some 0, some 5, some 4, some 1, some 2, some 3, none, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 2 3), (quad 1 4 5 6), 1, [4, 6, 12, 13],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 2), [some 0, none, some 2, some 1, some 3, some 4, some 5, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 3), [some 0, some 5, some 4, some 3, none, some 1, some 2, some 6]),
    ((1, 4), [some 0, some 1, none, some 4, some 5, some 3, some 2, some 6]),
    ((1, 5), [some 0, some 1, none, some 5, some 4, some 3, some 2, some 6]),
    ((1, 6), [some 0, some 5, some 4, some 3, some 2, some 1, none, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((4, 6), [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 2 3), (quad 3 4 5 6), 3, [1, 6, 13, 15],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 2), [some 0, none, some 2, some 1, some 3, some 4, some 5, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 3), [some 0, some 2, some 1, none, some 3, some 4, some 5, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]),
    ((3, 5), [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((4, 6), [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 2 3), (quad 3 4 5 6), 3, [9, 11, 15],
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
  ⟨(quad 0 1 2 3), (quad 3 4 5 6), 3, [6, 7, 10],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 2), [some 0, none, some 2, some 1, some 3, some 4, some 5, some 6]),
    ((0, 3), [some 0, none, some 3, some 2, some 1, some 4, some 5, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 3), [some 0, some 1, none, some 3, some 2, some 4, some 5, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]),
    ((3, 5), [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 2 3), (quad 3 4 5 6), 3, [11, 13, 15],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 3), [some 0, some 1, none, some 3, some 2, some 5, some 4, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]),
    ((3, 5), [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]),
    ((3, 6), [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((4, 6), [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 2 5), (quad 3 4 5 6), 5, [3, 8, 9, 13],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 2), [some 0, none, some 2, some 3, some 4, some 5, some 1, some 6]),
    ((0, 5), [some 0, none, some 5, some 4, some 3, some 2, some 1, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 5), [some 0, some 4, some 3, some 2, some 1, none, some 5, some 6]),
    ((2, 5), [some 0, some 4, some 3, some 2, none, some 5, some 1, some 6]),
    ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]),
    ((3, 5), [some 0, some 4, some 5, none, some 3, some 2, some 1, some 6]),
    ((3, 6), [some 0, some 4, some 5, some 1, some 2, some 3, none, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((4, 6), [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 2 3), (quad 3 4 5 6), 3, [4, 6, 10],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 2), [some 0, none, some 2, some 1, some 3, some 4, some 5, some 6]),
    ((0, 3), [some 0, none, some 3, some 1, some 2, some 4, some 5, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 3), [some 0, some 1, none, some 3, some 2, some 4, some 5, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]),
    ((3, 5), [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]),
    ((3, 6), [some 0, some 5, some 4, some 2, some 1, some 3, none, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩,
  ⟨(quad 0 1 2 3), (quad 3 4 5 6), 3, [1, 4, 6, 7],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 2), [some 0, none, some 2, some 1, some 3, some 4, some 5, some 6]),
    ((0, 3), [some 0, none, some 3, some 2, some 1, some 4, some 5, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 3), [some 0, some 2, some 1, none, some 3, some 4, some 5, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]),
    ((3, 5), [some 0, some 2, some 1, some 4, some 3, none, some 5, some 6]),
    ((3, 6), [some 0, some 5, some 4, some 1, some 2, some 3, none, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩
]

private def special : Plan :=
  ⟨(quad 0 1 2 3), (quad 3 4 5 6), 3, [7, 10, 11],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 3), [some 0, none, some 3, some 2, some 1, some 4, some 5, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 3), [some 0, some 1, none, some 3, some 2, some 4, some 5, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]),
    ((3, 5), [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]),
    ((3, 6), [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])]⟩

private def hits (allow : Fin 16 → Bool) : Nat → List (List (Fin 16)) → Bool
  | _, [] => true
  | 0, _::_ => false
  | n+1, row::rest => row.any fun e=>allow e && hits allow n (rest.filter fun mask=>!(mask.contains e))

private theorem hits_of_cover (allow : Fin 16 → Bool) (n : Nat) (rows : List (List (Fin 16)))
    (M : Finset (Fin 16)) (small : M.card≤n) (legal : ∀ e∈M,allow e=true)
    (cover : ∀ row∈rows,∃ e∈row,e∈M) :
    hits allow n rows=true := by
  induction n generalizing rows M with
  | zero =>
    cases rows with
    | nil => rfl
    | cons row rest =>
      obtain ⟨e,_,mem⟩ := cover row (List.mem_cons_self)
      have positive := Finset.card_pos.mpr ⟨e,mem⟩
      omega
  | succ n ih =>
    cases rows with
    | nil => rfl
    | cons row rest =>
      obtain ⟨e,eRow,eM⟩ := cover row (List.mem_cons_self)
      change row.any (fun e=>allow e && hits allow n (rest.filter fun mask=>!(mask.contains e)))=true
      refine List.any_eq_true.mpr ⟨e,eRow,Bool.and_eq_true_iff.mpr ⟨legal e eM,
        ih _ (M.erase e) (by rw [Finset.card_erase_of_mem eM];omega)
          (fun f h=>legal f (Finset.mem_of_mem_erase h)) ?_⟩⟩
      intro restRow inside
      have both := List.mem_filter.mp inside
      obtain ⟨f,fRow,fM⟩ := cover restRow (List.mem_cons_of_mem _ both.1)
      have ne : f≠e := by
        intro same
        subst f
        have absent := both.2
        simp [fRow] at absent
      exact ⟨f,fRow,Finset.mem_erase.mpr ⟨ne,fM⟩⟩

private theorem some_plan (plans : List Plan) (M : Finset (Fin 16)) (n : Nat) (allow : Fin 16 → Bool)
    (small : M.card≤n) (legal : ∀ e∈M,allow e=true)
    (checked : hits allow n (plans.map Plan.need)=false) :
    ∃ P∈plans, ∀ e∈P.need,e∉M := by
  by_contra absent
  have cover (row : List (Fin 16)) (inside : row∈plans.map Plan.need) : ∃ e∈row,e∈M := by
    obtain ⟨P,picked,rfl⟩ := List.mem_map.mp inside
    by_contra noHit
    exact absent ⟨P,picked,fun e h mem=>noHit ⟨e,h,mem⟩⟩
  have hit := hits_of_cover allow n (plans.map Plan.need) M small legal cover
  rw [checked] at hit
  contradiction

theorem chooseFour (M : Finset (Fin 16)) (small : M.card≤4) :
    ∃ P : Plan,Valid P ∧ ∀ e∈P.need,e∉M := by
  obtain ⟨P,mem,free⟩ := some_plan general M 4 (fun _=>true) small (by simp) (by decide +kernel)
  have checked : (general.all fun p=>decide (Valid p))=true := by decide +kernel
  exact ⟨P,of_decide_eq_true (List.all_eq_true.mp checked P mem),free⟩

theorem chooseFive (M : Finset (Fin 16)) (small : M.card≤5)
    (clear : ∀ e∈M,central e=false) :
    ∃ P : Plan,Valid P ∧ ∀ e∈P.need,e∉M := by
  obtain ⟨P,mem,free⟩ :=
    some_plan general M 5 (fun e=> !(central e)) small (by intro e h; simp [clear e h]) (by decide +kernel)
  have checked : (general.all fun p=>decide (Valid p))=true := by decide +kernel
  exact ⟨P,of_decide_eq_true (List.all_eq_true.mp checked P mem),free⟩

theorem chooseThree (M : Finset (Fin 16)) (small : M.card≤3) :
    ∃ P : Plan,Valid P ∧ (∀ e∈P.need,e∉M) ∧
      ((residue P false).card+(residue P true).card≤1 ∨ (P.overlap=3 ∧ 6∈M ∧ 13∈M)) := by
  by_cases easy : ∃ P∈strict,∀ e∈P.need,e∉M
  · obtain ⟨P,mem,free⟩ := easy
    have checked : (strict.all fun p=>decide
        (Valid p ∧ (residue p false).card+(residue p true).card≤1))=true := by decide +kernel
    have data := of_decide_eq_true (List.all_eq_true.mp checked P mem)
    exact ⟨P,data.1,free,.inl data.2⟩
  have member (i : Fin 16) (checked : hits (fun e=>decide (e≠i)) 3 (strict.map Plan.need)=false) :
      i∈M := by
    by_contra missing
    have legal (e : Fin 16) (mem : e∈M) : decide (e≠i)=true :=
      decide_eq_true (fun eq=>missing (eq ▸ mem))
    exact easy (some_plan strict M 3 _ small legal checked)
  have m6 := member 6 (by decide +kernel)
  have m8 := member 8 (by decide +kernel)
  have m13 := member 13 (by decide +kernel)
  have tri : ({6,8,13}:Finset (Fin 16))⊆M := by
    simp [Finset.insert_subset_iff,m6,m8,m13]
  have same : ({6,8,13}:Finset (Fin 16))=M :=
    Finset.eq_of_subset_of_card_le tri (by exact small.trans (by decide))
  refine ⟨special,by decide +kernel,?_ ,.inr ⟨by decide,m6,m13⟩⟩
  rw [←same]
  decide +kernel

#print axioms chooseFour
#print axioms chooseFive
#print axioms chooseThree
end Erdos556External.Odd37SixDetourPlans
