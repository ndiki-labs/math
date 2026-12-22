module
import all OddWideCore
import all OddTightExterior
import all TeamC31Triangle

namespace Erdos556External.TeamC31
open Erdos556
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem ramsey : RamseyProperty 31 121 :=
  OddWideEnd.go (m:=15) (by decide) (by decide)
    (fun F a b no => OddTightExterior.limit (by decide) F a b no)
    (@TeamC31Triangle.cycle_of_triangle)

theorem annexA : AnnexA 31 121 := (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 31 r ∧ r≤121 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC31
