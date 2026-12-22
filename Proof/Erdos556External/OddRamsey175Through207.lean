module
import all Erdos556.RamseyBridge
import all Erdos556External.OddRange175
import all Erdos556External.OddRange191

/-! Christian Hissibini, private. The exact neighbouring odd ranges follow
from their respective finite separator checks and actual colouring roots. -/
namespace Erdos556External.OddRamsey175Through207

open Erdos556
set_option autoImplicit false

theorem ramsey_extension (n : Nat) (low : 175≤n) (high : n≤207) (odd : n%2=1) :
    RamseyProperty n (4*n-3) := by
  by_cases first : n≤189
  · exact OddRange175.ramsey_extension n low first odd
  exact OddRange191.ramsey_extension n (by omega) high odd

theorem annexA_extension (n : Nat) (low : 175≤n) (high : n≤207) (odd : n%2=1) :
    AnnexA n (4*n-3) :=
  (annexA_iff_ramseyProperty (by omega)).mpr (ramsey_extension n low high odd)

theorem least_order (n : Nat) (low : 175≤n) (high : n≤207) (odd : n%2=1) :
    ∃ r : Nat,IsCycleRamseyNumber n r ∧ r≤4*n-3 :=
  leastCycleRamseyOrder (ramsey_extension n low high odd)

#print axioms ramsey_extension
#print axioms annexA_extension
#print axioms least_order

end Erdos556External.OddRamsey175Through207
