module
import all OddWideCore
import all OddTightExterior
import all TeamC21Triangle

namespace Erdos556External.TeamC21
open Erdos556
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem ramsey : RamseyProperty 21 81 :=
  OddWideEnd.go (m:=10) (by decide) (by decide)
    (fun F a b no => OddTightExterior.limit (by decide) F a b no)
    (@TeamC21Triangle.cycle_of_triangle)

theorem annexA : AnnexA 21 81 := (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 21 r ∧ r≤81 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC21
