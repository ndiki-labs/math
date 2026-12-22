module
import all OddWideCore
import all OddTightExterior
import all TeamC27Triangle

namespace Erdos556External.TeamC27
open Erdos556
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem ramsey : RamseyProperty 27 105 :=
  OddWideEnd.go (m:=13) (by decide) (by decide)
    (fun F a b no => OddTightExterior.limit (by decide) F a b no)
    (@TeamC27Triangle.cycle_of_triangle)

theorem annexA : AnnexA 27 105 := (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 27 r ∧ r≤105 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC27
