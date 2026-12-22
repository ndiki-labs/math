module
import all RamseyC11.LowerBound.Part01
import all Erdos556.RamseyBridge

/- Christian Hissibini. The four-block construction in the C11 development
   already quantifies over the cycle length. Both formulations use the
   same successor modulo n and the same undirected colourings. -/
namespace Erdos556External.OddEquality
open Erdos556
set_option autoImplicit false

theorem same_property (n N : Nat) :
    RamseyProperty n N ↔ RamseyC11.FourBlock.HasRamseyProperty n N := Iff.rfl

theorem lower (n : Nat) (minimum : 5 ≤ n) (odd : n % 2 = 1) :
    ∀ N < 4 * n - 3, ¬ RamseyProperty n N := by
  intro N hN hRamsey
  exact RamseyC11.FourBlock.no_ramsey_through (n - 1) n N
    (by omega) (by omega) odd (by omega) ((same_property n N).mp hRamsey)

theorem exact_of_upper (n : Nat) (minimum : 5 ≤ n) (odd : n % 2 = 1)
    (upper : RamseyProperty n (4 * n - 3)) :
    IsCycleRamseyNumber n (4 * n - 3) :=
  ⟨upper, lower n minimum odd⟩

theorem exact_of_master (upper : MasterStatement) :
    ∀ n : Nat, 5 ≤ n → n % 2 = 1 → IsCycleRamseyNumber n (4 * n - 3) :=
  fun n h ho => exact_of_upper n h ho (upper n (by omega))

#print axioms same_property
#print axioms lower
#print axioms exact_of_upper
#print axioms exact_of_master
end Erdos556External.OddEquality
