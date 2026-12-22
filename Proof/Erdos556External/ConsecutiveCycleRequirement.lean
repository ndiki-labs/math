module
import all Erdos556.Statement

/-! Private #556, Christian Hissibini. Exact OPEN Ramsey obligation.
No axiom or theorem supplies this requirement. Cycles are simple and
include their closing edge; a path/circumference statement is not substituted.
-/
namespace Erdos556External.ConsecutiveCycleRequirement
set_option autoImplicit false

def TwoColourCycle {N : Nat} (n : Nat) (paint : Fin N → Fin N → Bool) : Prop :=
  ∃ vertices : Fin n → Fin N, Function.Injective vertices ∧
    ∃ shade : Bool, ∀ i,paint (vertices i) (vertices (Erdos556.next i))=shade

def Upper (m : Nat) : Prop :=
  ∀ paint : Fin (3*m+1) → Fin (3*m+1) → Bool,
    (∀ x y,paint x y=paint y x) →
    TwoColourCycle (2*m+1) paint ∨ TwoColourCycle (2*m+2) paint

end Erdos556External.ConsecutiveCycleRequirement
