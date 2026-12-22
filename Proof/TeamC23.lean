module
import all OddWideCore
import all OddTightExterior
import all TeamC23Triangle

namespace Erdos556External.TeamC23
open Erdos556
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem ramsey : RamseyProperty 23 89 :=
  OddWideEnd.go (m:=11) (by decide) (by decide)
    (fun F a b no => OddTightExterior.limit (by decide) F a b no)
    (@TeamC23Triangle.cycle_of_triangle)

theorem annexA : AnnexA 23 89 := (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 23 r ∧ r≤89 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC23
