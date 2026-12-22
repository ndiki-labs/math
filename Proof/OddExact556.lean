module
import all MasterScopeR180
import all OddLower556

/- Christian Hissibini. Corollary of the universal upper bound. -/
namespace Erdos556External.OddEquality
open Erdos556
set_option autoImplicit false

theorem odd_exact :
    ∀ n : Nat, 5 ≤ n → n % 2 = 1 → IsCycleRamseyNumber n (4 * n - 3) :=
  exact_of_master Erdos556External.MasterScopeR180.master

#print axioms odd_exact
end Erdos556External.OddEquality
