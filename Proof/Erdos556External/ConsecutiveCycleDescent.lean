module
import all Erdos556External.EvenCycleShortening
import all Erdos556External.ConsecutiveCycleRequirement

/-! Private #556, Christian Hissibini. Necessary Ramsey consumer.
Actual simple cycles descend by the proved odd/even shortcuts. The
existence of a sufficiently long monochromatic cycle remains an EXPLICIT
OPEN premise. This module proves no circumference bound.
WIP pending clean/fresh replay and native admission.
-/
namespace Erdos556External.ConsecutiveCycleDescent
open RamseyC9 ExteriorBlockReduction ConsecutiveCycleRequirement
set_option autoImplicit false

theorem pair_from_long_cycle {N m k : Nat} (three : 3≤m) (G H : Graph N)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y) (long : 2*m+1≤k)
    (cycle : ContainsExact G k ∨ ContainsExact H k) :
    (ContainsExact G (2*m+1) ∨ ContainsExact H (2*m+1)) ∨
    (ContainsExact G (2*m+2) ∨ ContainsExact H (2*m+2)) := by
  have descend : ∀ j,2*m+1≤j → (ContainsExact G j ∨ ContainsExact H j) →
      (ContainsExact G (2*m+1) ∨ ContainsExact H (2*m+1)) ∨
      (ContainsExact G (2*m+2) ∨ ContainsExact H (2*m+2)) := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro lower actual
      by_cases oddTarget : j=2*m+1
      · exact Or.inl (oddTarget ▸ actual)
      by_cases evenTarget : j=2*m+2
      · exact Or.inr (evenTarget ▸ actual)
      by_cases even : j%2=0
      · have length : j=2*(j/2) := by omega
        have shortened : ContainsExact G (2*(j/2)-2) ∨ ContainsExact H (2*(j/2)-2) := by
          rw [length] at actual
          rcases actual with first | second
          · exact EvenCycleShortening.shorten_even_cycle_by_two (by omega) G H covers first
          · exact (EvenCycleShortening.shorten_even_cycle_by_two (by omega) H G
              (fun x y different => (covers x y different).symm) second).symm
        exact ih _ (by omega) (by omega) shortened
      · have length : j=2*(j/2)+1 := by omega
        have shortened : ContainsExact G (2*(j/2)) ∨ ContainsExact H (2*(j/2)) := by
          rw [length] at actual
          rcases actual with ⟨vertices,distinct,rim⟩ | ⟨vertices,distinct,rim⟩
          · exact OddCycleShortening.even_cycle_of_odd_cycle (by omega) G H vertices distinct rim
              (fun i j different => covers _ _ (fun equal => different (distinct equal)))
          · exact (OddCycleShortening.even_cycle_of_odd_cycle (by omega) H G vertices distinct rim
              (fun i j different => (covers _ _ (fun equal => different (distinct equal))).symm)).symm
        exact ih _ (by omega) (by omega) shortened
  exact descend k long cycle

theorem upper_from_long_cycles {m : Nat} (three : 3≤m)
    (longCycles : ∀ paint : Fin (3*m+1) → Fin (3*m+1) → Bool,
      (∀ x y,paint x y=paint y x) →
      ∃ k,2*m+1≤k ∧ TwoColourCycle k paint) : Upper m := by
  intro paint symmetric
  let G : Graph (3*m+1) := {
    Adj := fun x y => x≠y ∧ paint x y=true
    symmetric := fun edge => ⟨Ne.symm edge.1,(symmetric _ _).trans edge.2⟩
    loopless := fun x edge => edge.1 rfl }
  let H : Graph (3*m+1) := {
    Adj := fun x y => x≠y ∧ paint x y=false
    symmetric := fun edge => ⟨Ne.symm edge.1,(symmetric _ _).trans edge.2⟩
    loopless := fun x edge => edge.1 rfl }
  have covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y := by
    intro x y different
    cases shade : paint x y
    · exact Or.inr ⟨different,shade⟩
    · exact Or.inl ⟨different,shade⟩
  obtain ⟨k,long,vertices,distinct,shade,rim⟩ := longCycles paint symmetric
  have actual : ContainsExact G k ∨ ContainsExact H k := by
    have different : ∀ i,vertices i≠vertices (Erdos556.next i) :=
      fun i equal => Erdos556.next_ne (by omega) i (distinct equal)
    cases shade
    · exact Or.inr ⟨vertices,distinct,fun i => ⟨different i,rim i⟩⟩
    · exact Or.inl ⟨vertices,distinct,fun i => ⟨different i,rim i⟩⟩
  have liftTrue (n : Nat) (given : ContainsExact G n) : TwoColourCycle n paint := by
    obtain ⟨order,orderDistinct,edges⟩ := given
    exact ⟨order,orderDistinct,true,fun i => (edges i).2⟩
  have liftFalse (n : Nat) (given : ContainsExact H n) : TwoColourCycle n paint := by
    obtain ⟨order,orderDistinct,edges⟩ := given
    exact ⟨order,orderDistinct,false,fun i => (edges i).2⟩
  rcases pair_from_long_cycle three G H covers long actual with odd | even
  · exact Or.inl (odd.elim (liftTrue _) (liftFalse _))
  · exact Or.inr (even.elim (liftTrue _) (liftFalse _))

#check pair_from_long_cycle
#print axioms pair_from_long_cycle
#check upper_from_long_cycles
#print axioms upper_from_long_cycles
end Erdos556External.ConsecutiveCycleDescent
