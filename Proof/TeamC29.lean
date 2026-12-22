module
import all OddWideCore
import all OddTightExterior
import all TeamC29Triangle

namespace Erdos556External.TeamC29
open Erdos556
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem ramsey : RamseyProperty 29 113 :=
  OddWideEnd.go (m:=14) (by decide) (by decide)
    (fun F a b no => OddTightExterior.limit (by decide) F a b no)
    (@TeamC29Triangle.cycle_of_triangle)

theorem annexA : AnnexA 29 113 := (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 29 r ∧ r≤113 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC29
