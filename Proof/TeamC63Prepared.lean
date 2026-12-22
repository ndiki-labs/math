module
import all Erdos556.RamseyBridge
import all TeamC63Ordinary
import all Odd31LateDeparture

namespace Erdos556External.TeamC63Prepared
open Erdos556 TeamC63Ordinary
set_option autoImplicit false

theorem ramsey (three : ShortCase 3) (six : ShortCase 6) : RamseyProperty 63 249 :=
  Odd31LateDeparture.ramsey (Odd31CycleMixed.oracle (short three six) (close three six))

theorem annexA (three : ShortCase 3) (six : ShortCase 6) : AnnexA 63 249 :=
  (annexA_iff_ramseyProperty (by decide)).mpr (ramsey three six)

theorem least_order (three : ShortCase 3) (six : ShortCase 6) : ∃ r, IsCycleRamseyNumber 63 r ∧ r≤249 :=
  leastCycleRamseyOrder (ramsey three six)

#check @ramsey
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC63Prepared
