module
import all Odd35LocalRoute

namespace Erdos556External.WeightedMissingData
open Odd35LocalRoute
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000

abbrev Edge := Fin 8 × Fin 8
abbrev Charge := Fin 4 × Fin 8

inductive Kind where
  | first | outer | last | firstOuter | outerLast
deriving DecidableEq

def ports : Kind → List (Fin 4×Fin 4)
  | .first => [(0,2)]
  | .outer => [(0,3)]
  | .last => [(1,3)]
  | .firstOuter => [(0,2),(0,3)]
  | .outerLast => [(0,3),(1,3)]

abbrev count (kind : Kind) : Nat := (ports kind).length
abbrev Label (kind : Kind) := Fin (8+count kind)

def need (kind : Kind) : Nat := if count kind=1 then 3 else 6

def slot (h : Fin 5) (r : Fin 4) : Fin 8 := ⟨h.val+r.val,by have a:=h.isLt;have b:=r.isLt;omega⟩

def port (kind : Kind) (i : Fin (count kind)) : Fin 4×Fin 4 := (ports kind)[i.val]

def core (kind : Kind) (a : Fin 8) : Label kind := a.castAdd (count kind)
def extra (kind : Kind) (i : Fin (count kind)) : Label kind := i.natAdd 8

def same {kind : Kind} (a b x y : Label kind) : Prop :=
  (a=x ∧ b=y) ∨ (a=y ∧ b=x)

instance {kind : Kind} (a b x y : Label kind) : Decidable (same a b x y) := by
  unfold same
  infer_instance

def known (kind : Kind) (h : Fin 5) (a b : Label kind) : Prop :=
  (∃ i : Fin 7,same a b (core kind i.castSucc) (core kind i.succ)) ∨
  (∃ i : Fin (count kind),
    same a b (core kind (slot h (port kind i).1)) (extra kind i) ∨
    same a b (core kind (slot h (port kind i).2)) (extra kind i))

instance (kind : Kind) (h : Fin 5) (a b : Label kind) : Decidable (known kind h a b) := by
  unfold known
  infer_instance

def charged (h : Fin 5) (e : Edge) : List Charge :=
  (List.finRange 4).flatMap fun r=>
    if slot h r=e.1 then [(r,e.2)] else if slot h r=e.2 then [(r,e.1)] else []

theorem charged_sound {h : Fin 5} {e : Edge} {a : Charge} (mem : a∈charged h e) :
    (slot h a.1=e.1 ∧ a.2=e.2) ∨ (slot h a.1=e.2 ∧ a.2=e.1) := by
  unfold charged at mem
  obtain ⟨r,_,ready⟩ := List.mem_flatMap.mp mem
  by_cases left : slot h r=e.1
  · rw [if_pos left,List.mem_singleton] at ready
    subst a
    exact Or.inl ⟨left,rfl⟩
  rw [if_neg left] at ready
  by_cases right : slot h r=e.2
  · rw [if_pos right,List.mem_singleton] at ready
    subst a
    exact Or.inr ⟨right,rfl⟩
  rw [if_neg right] at ready
  exact False.elim (List.not_mem_nil ready)

structure Rule (kind : Kind) where
  chords : List Edge
  toll : Nat
  route : List (Label kind)

def usable (kind : Kind) (h : Fin 5) (r : Rule kind) (i j : Label kind) : Prop :=
  known kind h i j ∨ ∃ e∈r.chords,same i j (core kind e.1) (core kind e.2)

instance (kind : Kind) (h : Fin 5) (r : Rule kind) (i j : Label kind) :
    Decidable (usable kind h r i j) := by
  unfold usable
  infer_instance

def valid (kind : Kind) (h : Fin 5) (r : Rule kind) : Prop :=
  r.chords≠[] ∧ (∀ e∈r.chords,r.toll≤(charged h e).length) ∧
  Detour (q:=7) (core kind 0) (core kind 7) r.route (usable kind h r)

instance (kind : Kind) (h : Fin 5) (r : Rule kind) : Decidable (valid kind h r) := by
  unfold valid
  infer_instance

def loops (h : Fin 5) : List Charge :=
  (List.finRange 4).map fun r=>(r,slot h r)

def possibleCharges {kind : Kind} (h : Fin 5) (rules : List (Rule kind)) : List Charge :=
  rules.flatMap fun r=>r.chords.flatMap (charged h)

def sound (kind : Kind) (h : Fin 5) (rules : List (Rule kind)) : Prop :=
  (∀ r∈rules,valid kind h r) ∧
  need kind≤(rules.map Rule.toll).sum ∧
  (loops h++possibleCharges h rules).Nodup

instance (kind : Kind) (h : Fin 5) (rules : List (Rule kind)) : Decidable (sound kind h rules) := by
  unfold sound
  infer_instance

-- Only detour witnesses and the corresponding charged chords are stored.
def rules (kind : Kind) (h : Fin 5) : List (Rule kind) :=
  match kind, h.val with
  | .first, 0 => [
      ⟨[(1,3)], 2, [0, 8, 2, 1, 3, 4, 5, 6, 7]⟩,
      ⟨[(1,6), (3,7)], 1, [0, 8, 2, 1, 6, 5, 4, 3, 7]⟩
    ]
  | .first, 1 => [
      ⟨[(0,2)], 1, [0, 2, 1, 8, 3, 4, 5, 6, 7]⟩,
      ⟨[(2,4)], 2, [0, 1, 8, 3, 2, 4, 5, 6, 7]⟩
    ]
  | .first, 2 => [
      ⟨[(1,3)], 1, [0, 1, 3, 2, 8, 4, 5, 6, 7]⟩,
      ⟨[(3,5)], 2, [0, 1, 2, 8, 4, 3, 5, 6, 7]⟩
    ]
  | .first, 3 => [
      ⟨[(2,4)], 1, [0, 1, 2, 4, 3, 8, 5, 6, 7]⟩,
      ⟨[(4,6)], 2, [0, 1, 2, 3, 8, 5, 4, 6, 7]⟩
    ]
  | .first, 4 => [
      ⟨[(3,5)], 1, [0, 1, 2, 3, 5, 4, 8, 6, 7]⟩,
      ⟨[(5,7)], 2, [0, 1, 2, 3, 4, 8, 6, 5, 7]⟩
    ]

  | .outer, 0 => [
      ⟨[(1,4)], 1, [0, 8, 3, 2, 1, 4, 5, 6, 7]⟩,
      ⟨[(1,6), (2,7)], 1, [0, 8, 3, 4, 5, 6, 1, 2, 7]⟩,
      ⟨[(1,7), (2,6)], 1, [0, 8, 3, 4, 5, 6, 2, 1, 7]⟩
    ]
  | .outer, 1 => [
      ⟨[(0,3)], 1, [0, 3, 2, 1, 8, 4, 5, 6, 7]⟩,
      ⟨[(2,5)], 1, [0, 1, 8, 4, 3, 2, 5, 6, 7]⟩,
      ⟨[(2,7), (3,6)], 1, [0, 1, 8, 4, 5, 6, 3, 2, 7]⟩
    ]
  | .outer, 2 => [
      ⟨[(1,4)], 1, [0, 1, 4, 3, 2, 8, 5, 6, 7]⟩,
      ⟨[(3,6)], 1, [0, 1, 2, 8, 5, 4, 3, 6, 7]⟩,
      ⟨[(3,7), (4,6)], 1, [0, 1, 2, 8, 5, 6, 4, 3, 7]⟩
    ]
  | .outer, 3 => [
      ⟨[(2,5)], 1, [0, 1, 2, 5, 4, 3, 8, 6, 7]⟩,
      ⟨[(4,7)], 1, [0, 1, 2, 3, 8, 6, 5, 4, 7]⟩,
      ⟨[(4,6), (5,7)], 1, [0, 1, 2, 3, 8, 6, 4, 5, 7]⟩
    ]
  | .outer, 4 => [
      ⟨[(3,6)], 1, [0, 1, 2, 3, 6, 5, 4, 8, 7]⟩,
      ⟨[(1,6), (2,5)], 1, [0, 1, 6, 5, 2, 3, 4, 8, 7]⟩,
      ⟨[(3,5), (4,6)], 1, [0, 1, 2, 3, 5, 6, 4, 8, 7]⟩
    ]

  | .last, 0 => [
      ⟨[(0,2)], 2, [0, 2, 1, 8, 3, 4, 5, 6, 7]⟩,
      ⟨[(2,4)], 1, [0, 1, 8, 3, 2, 4, 5, 6, 7]⟩
    ]
  | .last, 1 => [
      ⟨[(1,3)], 2, [0, 1, 3, 2, 8, 4, 5, 6, 7]⟩,
      ⟨[(3,5)], 1, [0, 1, 2, 8, 4, 3, 5, 6, 7]⟩
    ]
  | .last, 2 => [
      ⟨[(2,4)], 2, [0, 1, 2, 4, 3, 8, 5, 6, 7]⟩,
      ⟨[(4,6)], 1, [0, 1, 2, 3, 8, 5, 4, 6, 7]⟩
    ]
  | .last, 3 => [
      ⟨[(3,5)], 2, [0, 1, 2, 3, 5, 4, 8, 6, 7]⟩,
      ⟨[(5,7)], 1, [0, 1, 2, 3, 4, 8, 6, 5, 7]⟩
    ]
  | .last, 4 => [
      ⟨[(4,6)], 2, [0, 1, 2, 3, 4, 6, 5, 8, 7]⟩,
      ⟨[(2,6), (3,6)], 1, [0, 1, 2, 6, 3, 4, 5, 8, 7]⟩
    ]

  | .firstOuter, 0 => [
      ⟨[(1,3)], 2, [0, 8, 2, 1, 3, 4, 5, 6, 7]⟩,
      ⟨[(1,4)], 1, [0, 9, 3, 2, 1, 4, 5, 6, 7]⟩,
      ⟨[(1,5), (3,6)], 1, [0, 8, 2, 1, 5, 4, 3, 6, 7]⟩,
      ⟨[(1,6), (3,7)], 1, [0, 8, 2, 1, 6, 5, 4, 3, 7]⟩,
      ⟨[(1,7), (2,6)], 1, [0, 9, 3, 4, 5, 6, 2, 1, 7]⟩
    ]
  | .firstOuter, 1 => [
      ⟨[(0,2)], 1, [0, 2, 1, 8, 3, 4, 5, 6, 7]⟩,
      ⟨[(0,3)], 1, [0, 3, 2, 1, 9, 4, 5, 6, 7]⟩,
      ⟨[(2,4)], 2, [0, 1, 8, 3, 2, 4, 5, 6, 7]⟩,
      ⟨[(2,5)], 1, [0, 1, 9, 4, 3, 2, 5, 6, 7]⟩,
      ⟨[(2,7), (3,6)], 1, [0, 1, 9, 4, 5, 6, 3, 2, 7]⟩
    ]
  | .firstOuter, 2 => [
      ⟨[(0,3)], 1, [0, 3, 4, 8, 2, 9, 5, 6, 7]⟩,
      ⟨[(1,3)], 1, [0, 1, 3, 2, 8, 4, 5, 6, 7]⟩,
      ⟨[(1,4)], 1, [0, 1, 4, 3, 2, 9, 5, 6, 7]⟩,
      ⟨[(3,5)], 2, [0, 1, 2, 8, 4, 3, 5, 6, 7]⟩,
      ⟨[(3,6)], 1, [0, 1, 2, 9, 5, 4, 3, 6, 7]⟩
    ]
  | .firstOuter, 3 => [
      ⟨[(1,4)], 1, [0, 1, 4, 5, 8, 3, 9, 6, 7]⟩,
      ⟨[(2,4)], 1, [0, 1, 2, 4, 3, 8, 5, 6, 7]⟩,
      ⟨[(2,5)], 1, [0, 1, 2, 5, 4, 3, 9, 6, 7]⟩,
      ⟨[(4,6)], 2, [0, 1, 2, 3, 8, 5, 4, 6, 7]⟩,
      ⟨[(4,7)], 1, [0, 1, 2, 3, 9, 6, 5, 4, 7]⟩
    ]
  | .firstOuter, 4 => [
      ⟨[(2,5)], 1, [0, 1, 2, 5, 6, 8, 4, 9, 7]⟩,
      ⟨[(3,5)], 1, [0, 1, 2, 3, 5, 4, 8, 6, 7]⟩,
      ⟨[(3,6)], 1, [0, 1, 2, 3, 6, 5, 4, 9, 7]⟩,
      ⟨[(5,7)], 2, [0, 1, 2, 3, 4, 8, 6, 5, 7]⟩,
      ⟨[(1,5), (2,7)], 1, [0, 1, 5, 6, 8, 4, 3, 2, 7]⟩
    ]

  | .outerLast, 0 => [
      ⟨[(0,2)], 2, [0, 2, 1, 9, 3, 4, 5, 6, 7]⟩,
      ⟨[(1,4)], 1, [0, 8, 3, 2, 1, 4, 5, 6, 7]⟩,
      ⟨[(2,4)], 1, [0, 1, 9, 3, 2, 4, 5, 6, 7]⟩,
      ⟨[(2,5)], 1, [0, 8, 3, 9, 1, 2, 5, 6, 7]⟩,
      ⟨[(2,6), (2,7)], 1, [0, 1, 9, 3, 4, 5, 6, 2, 7]⟩
    ]
  | .outerLast, 1 => [
      ⟨[(0,3)], 1, [0, 3, 2, 1, 8, 4, 5, 6, 7]⟩,
      ⟨[(1,3)], 2, [0, 1, 3, 2, 9, 4, 5, 6, 7]⟩,
      ⟨[(2,5)], 1, [0, 1, 8, 4, 3, 2, 5, 6, 7]⟩,
      ⟨[(3,5)], 1, [0, 1, 2, 9, 4, 3, 5, 6, 7]⟩,
      ⟨[(3,6)], 1, [0, 1, 8, 4, 9, 2, 3, 6, 7]⟩
    ]
  | .outerLast, 2 => [
      ⟨[(1,4)], 1, [0, 1, 4, 3, 2, 8, 5, 6, 7]⟩,
      ⟨[(2,4)], 2, [0, 1, 2, 4, 3, 9, 5, 6, 7]⟩,
      ⟨[(3,6)], 1, [0, 1, 2, 8, 5, 4, 3, 6, 7]⟩,
      ⟨[(4,6)], 1, [0, 1, 2, 3, 9, 5, 4, 6, 7]⟩,
      ⟨[(4,7)], 1, [0, 1, 2, 8, 5, 9, 3, 4, 7]⟩
    ]
  | .outerLast, 3 => [
      ⟨[(2,5)], 1, [0, 1, 2, 5, 4, 3, 8, 6, 7]⟩,
      ⟨[(3,5)], 2, [0, 1, 2, 3, 5, 4, 9, 6, 7]⟩,
      ⟨[(4,7)], 1, [0, 1, 2, 3, 8, 6, 5, 4, 7]⟩,
      ⟨[(5,7)], 1, [0, 1, 2, 3, 4, 9, 6, 5, 7]⟩,
      ⟨[(2,4), (3,7)], 1, [0, 1, 2, 4, 5, 6, 8, 3, 7]⟩
    ]
  | .outerLast, 4 => [
      ⟨[(3,6)], 1, [0, 1, 2, 3, 6, 5, 4, 8, 7]⟩,
      ⟨[(4,6)], 2, [0, 1, 2, 3, 4, 6, 5, 9, 7]⟩,
      ⟨[(0,6), (1,5)], 1, [0, 6, 5, 1, 2, 3, 4, 8, 7]⟩,
      ⟨[(1,6), (2,5)], 1, [0, 1, 6, 5, 2, 3, 4, 8, 7]⟩,
      ⟨[(2,6), (3,5)], 1, [0, 1, 2, 6, 5, 3, 4, 8, 7]⟩
    ]
  | _, _ => []

theorem certified (kind : Kind) (h : Fin 5) : sound kind h (rules kind h) := by
  cases kind <;> fin_cases h <;> decide +kernel

#print axioms certified
end Erdos556External.WeightedMissingData

