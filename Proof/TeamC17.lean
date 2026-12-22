module
import all C17Palette
import all C17FortyNine
import all TeamC17Triangle

namespace Erdos556External.TeamC17
open Erdos556
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem ramsey : RamseyProperty 17 65 :=
  C17End.go (fun F a b no => C17FortyNine.limit F a b no) (@TeamC17Triangle.cycle_of_triangle)

theorem annexA : AnnexA 17 65 := (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 17 r ∧ r≤65 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC17
