module
import all C51RankedBridgeCut
import all C51HamiltonPaidDispatch

/-! Reflect the ranked bridge conditions together with the historical
ordinary and Hamiltonian paid cuts. -/
namespace Erdos556External.C51RankedBridgeNumbers

open Even47Numerics
set_option autoImplicit false

def leftCheck (a δ h : Nat) : Bool :=
  (List.range (a/2+1-δ)).all fun i => decide (2*h<(a-1-(δ+i))*(δ+i))

private theorem left_sound {a δ h : Nat} (ok : leftCheck a δ h=true) :
    ∀ z,δ≤z → 2*z≤a → 2*h<(a-1-z)*z := by
  intro z lo hi
  have entry := List.all_eq_true.mp ok (z-δ) (List.mem_range.mpr (by omega))
  rw [show δ+(z-δ)=z by omega] at entry
  exact of_decide_eq_true entry

def check (a t b d h lower : Nat) : Bool :=
  decide (4<t ∧ 3≤a ∧ b<6*(d-t) ∧ 2≤d-t ∧
    (lower=1 ∨ (lower=2 ∧ h+2≤a)) ∧ a+14≤48 ∧ 48-a-lower+2≤t) &&
  leftCheck a (d-t) h &&
    (List.range (48-a-lower)).all fun j => decide (2*(h/(t-2-(48-a-lower)+j+1))+j<a-1)

theorem ready_sound {a t b d h lower : Nat} (ok : check a t b d h lower=true) :
    C51RankedBridgeCut.Ready a t b d h lower := by
  obtain ⟨firstParts,ranks⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨numbers,left⟩ := Bool.and_eq_true_iff.mp firstParts
  obtain ⟨few,aSize,bSize,degree,mode,roomA,roomT⟩ :
      4<t ∧ 3≤a ∧ b<6*(d-t) ∧ 2≤d-t ∧
        (lower=1 ∨ (lower=2 ∧ h+2≤a)) ∧ a+14≤48 ∧ 48-a-lower+2≤t :=
    of_decide_eq_true numbers
  refine ⟨few,aSize,bSize,degree,mode,roomA,roomT,left_sound left,?_⟩
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp ranks i (List.mem_range.mpr hi))

def Side (f : Nat → Nat) (s d t a b : Nat) : Prop :=
  ∃ h lower, f b+pairs a-pairs t-(h+1)≤f s ∧
    C51RankedBridgeCut.Ready (a-t) t (b-t) d h lower

def Paid (f : Nat → Nat) (s d t a b : Nat) : Prop :=
  C51HamiltonPaidDispatch.Paid 51 f s d t a b ∨ Side f s d t a b ∨ Side f s d t b a

def sideCheck (f : Nat → Nat) (s d t a b : Nat) : Bool :=
  let h := f b+pairs a-pairs t-(f s+1)
  decide (f b+pairs a-pairs t-(h+1)≤f s) &&
    (check (a-t) t (b-t) d h 1 || check (a-t) t (b-t) d h 2)

def reflects (f : Nat → Nat) (s d t a b : Nat) : Bool :=
  C51HamiltonPaidDispatch.reflects 51 f s d t a b ||
    (sideCheck f s d t a b || sideCheck f s d t b a)

private theorem side_sound {f : Nat → Nat} {s d t a b : Nat}
    (ok : sideCheck f s d t a b=true) : Side f s d t a b := by
  obtain ⟨cost,choice⟩ := Bool.and_eq_true_iff.mp ok
  rcases Bool.or_eq_true_iff.mp choice with once | twice
  · exact ⟨_,1,of_decide_eq_true cost,ready_sound once⟩
  exact ⟨_,2,of_decide_eq_true cost,ready_sound twice⟩

theorem sound {f : Nat → Nat} {s d t a b : Nat}
    (ok : reflects f s d t a b=true) : Paid f s d t a b := by
  rcases Bool.or_eq_true_iff.mp ok with standard | bridge
  · exact Or.inl (C51HamiltonPaidDispatch.sound standard)
  rcases Bool.or_eq_true_iff.mp bridge with left | right
  · exact Or.inr (Or.inl (side_sound left))
  exact Or.inr (Or.inr (side_sound right))

#print axioms sound
end Erdos556External.C51RankedBridgeNumbers
