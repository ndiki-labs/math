module
import Mathlib.Data.Fintype.Basic

/-! Christian Hissibini, private. A finite table bounds the weights
of cyclic sequences of compatible attachment rows with few usable joins. -/
namespace Erdos556External.C13CyclicRowBound

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

structure Rules (s : Nat) where
  weight : Fin s→Nat
  compatible : Fin s→Fin s→Bool
  usable : Fin s→Fin s→Bool

def allowed {s : Nat} (R : Rules s) (first current : Fin s) : List (Fin s)→Prop
  | [] => R.compatible current first=true
  | next::rest => R.compatible current next=true ∧ allowed R first next rest

def spent {s : Nat} (R : Rules s) (first current : Fin s) : List (Fin s)→Nat
  | [] => (R.usable current first).toNat
  | next::rest => (R.usable current next).toNat+spent R first next rest

def weight {s : Nat} (R : Rules s) (current : Fin s) (later : List (Fin s)) : Nat :=
  R.weight current+(later.map R.weight).sum

def bump {s : Nat} (R : Rules s) (previous : Vector (Vector Nat 2) s)
    (cur next : Fin s) (allow : Fin 2) : Nat :=
  if compatible : R.compatible cur next=true ∧ (R.usable cur next).toNat≤allow.val then
    previous[next.val][allow.val-(R.usable cur next).toNat]'(by omega)
  else 0

def scores {s : Nat} (R : Rules s) (first : Fin s) : Nat→Vector (Vector Nat 2) s
  | 0 => Vector.ofFn fun cur=>Vector.ofFn fun allow=>
      if R.compatible cur first=true ∧ (R.usable cur first).toNat≤allow.val then R.weight cur else 0
  | n+1 =>
    let previous := scores R first n
    Vector.ofFn fun cur=>Vector.ofFn fun allow=>
      R.weight cur+((List.finRange s).map (fun next=>bump R previous cur next allow)).foldl max 0

private theorem max_seed (xs : List Nat) (start : Nat) : start≤xs.foldl max start := by
  induction xs generalizing start with
  | nil => exact le_rfl
  | cons x xs ih => exact (Nat.le_max_left start x).trans (ih _)

private theorem max_on (xs : List Nat) (start x : Nat) (h : x∈xs) : x≤xs.foldl max start := by
  induction xs generalizing start with
  | nil => cases h
  | cons y xs ih =>
    rcases List.mem_cons.mp h with equal|after
    · subst y
      exact (Nat.le_max_right start x).trans (max_seed _ _)
    exact ih _ after

theorem sound {s : Nat} (R : Rules s) (first : Fin s) (later : List (Fin s)) (current : Fin s)
    (allow : Fin 2) (route : allowed R first current later) (budget : spent R first current later≤allow.val) :
    weight R current later≤(scores R first later.length)[current.val][allow.val] := by
  induction later generalizing current allow with
  | nil =>
    change R.compatible current first=true at route
    change (R.usable current first).toNat≤allow.val at budget
    simp [scores,weight,route,budget]
  | cons next rest ih =>
    change R.compatible current next=true ∧ allowed R first next rest at route
    change (R.usable current next).toNat+spent R first next rest≤allow.val at budget
    let left : Fin 2 := ⟨allow.val-(R.usable current next).toNat,by omega⟩
    have keep : spent R first next rest≤left.val := by
      change _≤allow.val-(R.usable current next).toNat
      omega
    have continued := ih next left route.2 keep
    have good : R.compatible current next=true ∧ (R.usable current next).toNat≤allow.val := ⟨route.1,by omega⟩
    have contribution := max_on ((List.finRange s).map (fun j=>bump R (scores R first rest.length) current j allow))
      0 _ (List.mem_map.mpr ⟨next,List.mem_finRange next,rfl⟩)
    unfold bump at contribution
    rw [dite_eq_left good] at contribution
    change weight R next rest≤(scores R first rest.length)[next.val][allow.val-(R.usable current next).toNat] at continued
    have total := continued.trans contribution
    simp only [List.length_cons,scores,Vector.getElem_ofFn]
    change R.weight current+weight R next rest≤R.weight current+
      ((List.finRange s).map (fun j=>bump R (scores R first rest.length) current j allow)).foldl max 0
    exact Nat.add_le_add_left total _

theorem certified {s : Nat} (R : Rules s) (first : Fin s) (limit : Nat)
    (bounds : Nat→Fin s→Fin 2→Nat)
    (initial : ∀ i p,R.compatible i first=true → (R.usable i first).toNat≤p.val →
      R.weight i≤bounds 0 i p)
    (advance : ∀ n, n<limit → ∀ i j p,R.compatible i j=true → (R.usable i j).toNat≤p.val →
      ∀ q : Fin 2,q.val=p.val-(R.usable i j).toNat →
      R.weight i+bounds n j q≤bounds (n+1) i p)
    (later : List (Fin s)) (fit : later.length≤limit) (current : Fin s) (allow : Fin 2)
    (route : allowed R first current later) (budget : spent R first current later≤allow.val) :
    weight R current later≤bounds later.length current allow := by
  induction later generalizing current allow with
  | nil => exact initial current allow route budget
  | cons next rest ih =>
    change R.compatible current next=true ∧ allowed R first next rest at route
    change (R.usable current next).toNat+spent R first next rest≤allow.val at budget
    let left : Fin 2 := ⟨allow.val-(R.usable current next).toNat,by omega⟩
    have keep : spent R first next rest≤left.val := by
      change _≤allow.val-(R.usable current next).toNat
      omega
    have inside : rest.length<limit := by simp only [List.length_cons] at fit;omega
    have tail := ih inside.le next left route.2 keep
    change R.weight current+weight R next rest≤bounds (rest.length+1) current allow
    exact (Nat.add_le_add_left tail _).trans
      (advance rest.length inside current next allow route.1 (by omega) left rfl)

#print axioms sound
end Erdos556External.C13CyclicRowBound
