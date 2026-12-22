module
import all Erdos556External.Odd112SeparatorExecutable

/-! Christian Hissibini, private candidate. In the three-part
separator check, the first two anchored sizes are interchangeable.
Verify only ordered pairs and recover the original Boolean premise. -/
namespace Erdos556External.Odd112OrderedSeparator

open Odd112SeparatorExecutable
set_option autoImplicit false

theorem threePoint_swap (m s t x y : Nat) :
    threePoint m s t x y=threePoint m s t y x := by
  let z := s+2*t-x-y
  let lo := (s+3)/4+offset m+1
  let f := AdaptiveTwoCutExecutable.cap m (offset m)
  let κ := credit m t
  let valid (a b : Nat) := lo≤a ∧ a<s ∧ lo≤b ∧ b<s ∧ lo≤z ∧ z<s
  let saved (a b : Nat) := max (κ a+κ b) (max (κ a+κ z) (κ b+κ z))
  have ordered : valid x y ↔ valid y x := by
    refine ⟨?_,?_⟩ <;> intro h <;>
      exact ⟨h.2.2.1,h.2.2.2.1,h.1,h.2.1,h.2.2.2.2⟩
  have sameZ : s+2*t-y-x=z := by dsimp only [z];omega
  have creditEq : saved x y=saved y x := by
    unfold saved
    rw [Nat.add_comm (κ x) (κ y),Nat.max_comm (κ x+κ z) (κ y+κ z)]
  have capEq : f x+f y+f z=f y+f x+f z := by rw [Nat.add_comm (f x) (f y)]
  unfold threePoint
  dsimp only
  rw [sameZ]
  change (if valid x y then decide (f x+f y+f z≤f s+saved x y) else true) =
    (if valid y x then decide (f y+f x+f z≤f s+saved y x) else true)
  simp only [ordered, creditEq, capEq]

def threeOrdered (m s t : Nat) : Bool :=
  (anchors m s).all fun x => (anchors m s).all fun y =>
    if x≤y then threePoint m s t x y else true

theorem three_of_ordered {m s t : Nat} (good : threeOrdered m s t=true) : three m s t=true := by
  unfold threeOrdered at good
  unfold three
  apply List.all_eq_true.mpr
  intro x hx
  apply List.all_eq_true.mpr
  intro y hy
  by_cases before : x≤y
  · have tests := List.all_eq_true.mp (List.all_eq_true.mp good x hx) y hy
    simpa only [ite_eq_left before] using tests
  have after : y≤x := by omega
  have tests := List.all_eq_true.mp (List.all_eq_true.mp good y hy) x hx
  rw [threePoint_swap]
  simpa only [ite_eq_left after] using tests

def checkOrdered (m : Nat) : Bool :=
  (List.range (4*m+1)).all fun i => (List.range 31).all fun t => threeOrdered m (4*m+1+i) t

theorem all_three_of_ordered {m : Nat} (good : checkOrdered m=true) : checkThree m=true := by
  unfold checkOrdered at good
  unfold checkThree
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro t ht
  exact three_of_ordered (List.all_eq_true.mp (List.all_eq_true.mp good i hi) t ht)

#print axioms all_three_of_ordered

end Erdos556External.Odd112OrderedSeparator
