module
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Sym.Sym2

/-! Each plan contains two overlapping quadruples and insertion orders
for all but at most four of their pairs. -/
namespace Erdos556External.Odd36FiveDetourPlans

set_option autoImplicit false
set_option maxRecDepth 32768

def code : Nat → Fin 6 × Fin 6
  | 1 => (0,2)
  | 2 => (0,3)
  | 3 => (0,4)
  | 4 => (0,5)
  | 5 => (1,3)
  | 6 => (1,4)
  | 7 => (1,5)
  | 8 => (2,4)
  | 9 => (2,5)
  | 10 => (3,5)
  | _ => (0,0)

def edge (i : Fin 11) : Sym2 (Fin 6) := s((code i.val).1,(code i.val).2)

theorem edge_injective : Function.Injective edge := by decide +kernel

theorem lookup (i j : Fin 6) (different : i≠j) (gap : i.val+1≠j.val ∧ j.val+1≠i.val) :
    ∃ k : Fin 11,k≠0 ∧ edge k=s(i,j) := by
  have checked : ∀ a b : Fin 6,a≠b → (a.val+1≠b.val ∧ b.val+1≠a.val) →
      ∃ k : Fin 11,k≠0 ∧ edge k=s(a,b) := by decide +kernel
  exact checked i j different gap

private def quad (a b c d : Fin 6) (i : Fin 4) : Fin 6 :=
  if i=0 then a else if i=1 then b else if i=2 then c else d

structure Plan where
  left : Fin 4 → Fin 6
  right : Fin 4 → Fin 6
  firstShared : Fin 6
  lastShared : Fin 6
  common : Fin 6
  need : List (Fin 11)
  routes : List ((Fin 6 × Fin 6) × List (Option (Fin 6)))

def pick (P : Plan) (right : Bool) : Fin 4 → Fin 6 := if right then P.right else P.left

def lookupRoute (P : Plan) (a b : Fin 6) : Option (List (Option (Fin 6))) :=
  ((P.routes.find? fun r=>decide (r.1=(a,b)))).map Prod.snd

def residue (P : Plan) (right : Bool) : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun ij=>ij.1 < ij.2 ∧ (lookupRoute P (pick P right ij.1) (pick P right ij.2)).isNone

def coreAllowed (P : Plan) (x y : Fin 6) : Prop :=
  x.val+1=y.val ∨ y.val+1=x.val ∨ ∃ e : Fin 11,e∈P.need ∧ edge e=s(x,y)

instance (P : Plan) (x y : Fin 6) : Decidable (coreAllowed P x y) := by
  unfold coreAllowed
  infer_instance

def allowed (P : Plan) (a b : Fin 6) : Option (Fin 6) → Option (Fin 6) → Prop
  | none, none => False
  | some x, none | none, some x => x=a ∨ x=b
  | some x, some y => coreAllowed P x y

private instance (P : Plan) (a b : Fin 6) (x y : Option (Fin 6)) :
    Decidable (allowed P a b x y) := by
  cases x <;> cases y <;> unfold allowed <;> infer_instance

def item (order : List (Option (Fin 6))) (i : Nat) : Option (Fin 6) := order[i]?.getD none

def OrderValid (P : Plan) (a b : Fin 6) (order : List (Option (Fin 6))) : Prop :=
  order.length=7 ∧ order.Nodup ∧ item order 0=some 0 ∧ item order 6=some 5 ∧
    ∀ i : Fin 6,allowed P a b (item order i.val) (item order (i.val+1))

private instance (P : Plan) (a b : Fin 6) (order : List (Option (Fin 6))) :
    Decidable (OrderValid P a b order) := by
  unfold OrderValid
  infer_instance

def AtWindow (P : Plan) (right : Bool) : Prop :=
  (∀ i : Fin 4,(pick P right i).val=0+i.val) ∨
  (∀ i : Fin 4,(pick P right i).val=1+i.val) ∨
  (∀ i : Fin 4,(pick P right i).val=2+i.val)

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
  ((Finset.univ.image P.left) ∩ (Finset.univ.image P.right) = {P.firstShared,P.lastShared}) ∧
  (∀ (side : Bool) (i j : Fin 4), i<j → PairValid P side i j) ∧
    (residue P false).card+(residue P true).card≤4 ∧ P.firstShared≠P.lastShared ∧
    coreAllowed P P.firstShared P.common ∧ coreAllowed P P.lastShared P.common ∧
    P.common≠P.firstShared ∧ P.common≠P.lastShared

instance (P : Plan) : Decidable (Valid P) := by
  unfold Valid StrictMono
  infer_instance

private def dense : List Plan := [
  ⟨(quad 0 1 2 3), (quad 2 3 4 5), 2, 3, 1, [5, 8],
    [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5]),
     ((0, 2), [some 0, none, some 2, some 1, some 3, some 4, some 5]),
     ((0, 3), [some 0, none, some 3, some 1, some 2, some 4, some 5]),
     ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5]),
     ((1, 3), [some 0, some 1, none, some 3, some 2, some 4, some 5]),
     ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5]),
     ((2, 4), [some 0, some 1, some 3, some 2, none, some 4, some 5]),
     ((2, 5), [some 0, some 1, some 3, some 4, some 2, none, some 5]),
     ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5]),
     ((3, 5), [some 0, some 1, some 2, some 4, some 3, none, some 5]),
     ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5])]⟩,
  ⟨(quad 0 1 2 3), (quad 1 2 4 5), 1, 2, 0, [1, 6, 10],
    [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5]),
     ((0, 2), [some 0, none, some 2, some 1, some 4, some 3, some 5]),
     ((0, 3), [some 0, none, some 3, some 2, some 1, some 4, some 5]),
     ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5]),
     ((1, 3), [some 0, some 2, some 1, none, some 3, some 4, some 5]),
     ((1, 4), [some 0, some 2, some 1, none, some 4, some 3, some 5]),
     ((1, 5), [some 0, some 2, some 3, some 4, some 1, none, some 5]),
     ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5]),
     ((2, 4), [some 0, some 1, some 2, none, some 4, some 3, some 5]),
     ((2, 5), [some 0, some 1, some 4, some 3, some 2, none, some 5]),
     ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5])]⟩,
  ⟨(quad 0 1 2 3), (quad 1 3 4 5), 1, 3, 0, [2, 7, 8],
    [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5]),
     ((0, 3), [some 0, none, some 3, some 4, some 2, some 1, some 5]),
     ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5]),
     ((1, 3), [some 0, some 1, none, some 3, some 2, some 4, some 5]),
     ((1, 4), [some 0, some 3, some 2, some 1, none, some 4, some 5]),
     ((1, 5), [some 0, some 3, some 4, some 2, some 1, none, some 5]),
     ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5]),
     ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5]),
     ((3, 5), [some 0, some 1, some 2, some 4, some 3, none, some 5]),
     ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5])]⟩,
  ⟨(quad 0 1 2 3), (quad 1 2 4 5), 1, 2, 3, [3, 5, 6, 9],
    [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5]),
     ((0, 2), [some 0, none, some 2, some 1, some 3, some 4, some 5]),
     ((0, 3), [some 0, none, some 3, some 2, some 1, some 4, some 5]),
     ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5]),
     ((1, 3), [some 0, some 4, some 3, none, some 1, some 2, some 5]),
     ((1, 4), [some 0, some 1, none, some 4, some 3, some 2, some 5]),
     ((1, 5), [some 0, some 4, some 3, some 2, some 1, none, some 5]),
     ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5]),
     ((2, 4), [some 0, some 1, some 3, some 2, none, some 4, some 5]),
     ((2, 5), [some 0, some 1, some 4, some 3, some 2, none, some 5]),
     ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5])]⟩,
  ⟨(quad 0 1 2 3), (quad 1 2 4 5), 1, 2, 0, [1, 3, 5],
    [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5]),
     ((0, 2), [some 0, none, some 2, some 1, some 3, some 4, some 5]),
     ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5]),
     ((1, 3), [some 0, some 2, some 1, none, some 3, some 4, some 5]),
     ((1, 4), [some 0, some 2, some 3, some 1, none, some 4, some 5]),
     ((1, 5), [some 0, some 4, some 3, some 2, some 1, none, some 5]),
     ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5]),
     ((2, 4), [some 0, some 1, some 3, some 2, none, some 4, some 5]),
     ((2, 5), [some 0, some 4, some 3, some 1, some 2, none, some 5]),
     ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5])]⟩
]
private def general : List Plan := [
  ⟨(quad 0 1 2 3), (quad 2 3 4 5), 2, 3, 1, [5],
    [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5]),
     ((0, 2), [some 0, none, some 2, some 1, some 3, some 4, some 5]),
     ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5]),
     ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5]),
     ((2, 4), [some 0, some 1, some 3, some 2, none, some 4, some 5]),
     ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5]),
     ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5])]⟩,
  ⟨(quad 0 1 2 3), (quad 2 3 4 5), 2, 3, 4, [8],
    [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5]),
     ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5]),
     ((1, 3), [some 0, some 1, none, some 3, some 2, some 4, some 5]),
     ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5]),
     ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5]),
     ((3, 5), [some 0, some 1, some 2, some 4, some 3, none, some 5]),
     ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5])]⟩,
  ⟨(quad 0 2 3 4), (quad 1 2 4 5), 2, 4, 1, [3, 6, 10],
    [((0, 2), [some 0, none, some 2, some 1, some 4, some 3, some 5]),
     ((0, 3), [some 0, none, some 3, some 2, some 1, some 4, some 5]),
     ((0, 4), [some 0, none, some 4, some 1, some 2, some 3, some 5]),
     ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5]),
     ((1, 4), [some 0, some 4, none, some 1, some 2, some 3, some 5]),
     ((1, 5), [some 0, some 4, some 3, some 2, some 1, none, some 5]),
     ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5]),
     ((2, 4), [some 0, some 1, some 2, none, some 4, some 3, some 5]),
     ((2, 5), [some 0, some 1, some 4, some 3, some 2, none, some 5]),
     ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5]),
     ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5])]⟩,
  ⟨(quad 0 1 2 3), (quad 2 3 4 5), 2, 3, 0, [1, 2, 7],
    [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5]),
     ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5]),
     ((1, 3), [some 0, some 2, some 1, none, some 3, some 4, some 5]),
     ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5]),
     ((2, 4), [some 0, some 3, some 4, none, some 2, some 1, some 5]),
     ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5]),
     ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5])]⟩,
  ⟨(quad 0 1 2 3), (quad 2 3 4 5), 2, 3, 5, [1, 9, 10],
    [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5]),
     ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5]),
     ((1, 3), [some 0, some 2, some 1, none, some 3, some 4, some 5]),
     ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5]),
     ((2, 4), [some 0, some 1, some 2, none, some 4, some 3, some 5]),
     ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5]),
     ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5])]⟩,
  ⟨(quad 0 1 2 3), (quad 1 3 4 5), 1, 3, 2, [3, 6, 7, 9],
    [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5]),
     ((0, 2), [some 0, none, some 2, some 3, some 4, some 1, some 5]),
     ((0, 3), [some 0, none, some 3, some 2, some 1, some 4, some 5]),
     ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5]),
     ((1, 3), [some 0, some 4, some 3, none, some 1, some 2, some 5]),
     ((1, 4), [some 0, some 1, none, some 4, some 3, some 2, some 5]),
     ((1, 5), [some 0, some 4, some 3, some 2, some 1, none, some 5]),
     ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5]),
     ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5]),
     ((3, 5), [some 0, some 4, some 1, some 2, some 3, none, some 5]),
     ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5])]⟩,
  ⟨(quad 0 1 2 4), (quad 2 3 4 5), 2, 4, 1, [6, 9, 10],
    [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5]),
     ((0, 2), [some 0, none, some 2, some 1, some 4, some 3, some 5]),
     ((0, 4), [some 0, none, some 4, some 1, some 2, some 3, some 5]),
     ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5]),
     ((1, 4), [some 0, some 1, none, some 4, some 3, some 2, some 5]),
     ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5]),
     ((2, 4), [some 0, some 1, some 2, none, some 4, some 3, some 5]),
     ((2, 5), [some 0, some 1, some 4, some 3, some 2, none, some 5]),
     ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5]),
     ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5])]⟩,
  ⟨(quad 0 1 2 3), (quad 2 3 4 5), 2, 3, 5, [3, 9, 10],
    [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5]),
     ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5]),
     ((1, 3), [some 0, some 4, some 3, none, some 1, some 2, some 5]),
     ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5]),
     ((2, 4), [some 0, some 1, some 2, none, some 4, some 3, some 5]),
     ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5]),
     ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5])]⟩,
  ⟨(quad 0 1 2 3), (quad 1 3 4 5), 1, 3, 0, [1, 2, 6],
    [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5]),
     ((0, 3), [some 0, none, some 3, some 2, some 1, some 4, some 5]),
     ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5]),
     ((1, 3), [some 0, some 2, some 1, none, some 3, some 4, some 5]),
     ((1, 4), [some 0, some 3, some 2, some 1, none, some 4, some 5]),
     ((1, 5), [some 0, some 2, some 3, some 4, some 1, none, some 5]),
     ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5]),
     ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5]),
     ((3, 5), [some 0, some 2, some 1, some 4, some 3, none, some 5]),
     ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5])]⟩
]
private def hits (allow : Fin 11 → Bool) : Nat → List (List (Fin 11)) → Bool
  | _, [] => true
  | 0, _::_ => false
  | n+1, row::rest => row.any fun e=>allow e && hits allow n (rest.filter fun mask=>!(mask.contains e))

private theorem hits_of_cover (allow : Fin 11 → Bool) (n : Nat) (rows : List (List (Fin 11)))
    (M : Finset (Fin 11)) (small : M.card≤n) (legal : ∀ e∈M,allow e=true)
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

private theorem some_plan (plans : List Plan) (M : Finset (Fin 11)) (n : Nat) (allow : Fin 11 → Bool)
    (small : M.card≤n) (legal : ∀ e∈M,allow e=true)
    (checked : hits allow n (plans.map Plan.need)=false) :
    ∃ P∈plans, ∀ e∈P.need,e∉M := by
  by_contra absent
  have cover (row : List (Fin 11)) (inside : row∈plans.map Plan.need) : ∃ e∈row,e∈M := by
    obtain ⟨P,picked,rfl⟩ := List.mem_map.mp inside
    by_contra noHit
    exact absent ⟨P,picked,fun e h mem=>noHit ⟨e,h,mem⟩⟩
  have hit := hits_of_cover allow n (plans.map Plan.need) M small legal cover
  rw [checked] at hit
  contradiction


theorem chooseFour (M : Finset (Fin 11)) (small : M.card≤4) :
    ∃ P : Plan,Valid P ∧ ∀ e∈P.need,e∉M := by
  obtain ⟨P,mem,free⟩ := some_plan general M 4 (fun _=>true) small (by simp) (by decide +kernel)
  have checked : (general.all fun p=>decide (Valid p))=true := by decide +kernel
  exact ⟨P,of_decide_eq_true (List.all_eq_true.mp checked P mem),free⟩

theorem chooseTwo (M : Finset (Fin 11)) (small : M.card≤2) :
    ∃ P : Plan,Valid P ∧ (∀ e∈P.need,e∉M) ∧ (residue P false).card+(residue P true).card≤1 := by
  obtain ⟨P,mem,free⟩ := some_plan dense M 2 (fun _=>true) small (by simp) (by decide +kernel)
  have checked : (dense.all fun p=>decide (Valid p ∧
      (residue p false).card+(residue p true).card≤1))=true := by decide +kernel
  have valid := of_decide_eq_true (List.all_eq_true.mp checked P mem)
  exact ⟨P,valid.1,free,valid.2⟩

#print axioms chooseFour
#print axioms chooseTwo
end Erdos556External.Odd36FiveDetourPlans
