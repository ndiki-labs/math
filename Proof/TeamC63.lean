module
import all TeamC63Prepared
import all Odd31ThreeDetour10
import all Odd31SixDetour10

namespace Erdos556External.TeamC63
open Erdos556
set_option autoImplicit false

private theorem three : TeamC63Ordinary.ShortCase 3 := by
  intro V _ δ p G minimum density stock low high P Q apart
  exact Odd31ThreeDetour10.extend G minimum density stock low high P Q apart

private theorem six : TeamC63Ordinary.ShortCase 6 := by
  intro V _ δ p G minimum density stock low high P Q apart
  exact Odd31SixDetour10.extend G minimum density stock low high P Q apart

theorem ramsey : RamseyProperty 63 249 := TeamC63Prepared.ramsey three six

theorem annexA : AnnexA 63 249 := TeamC63Prepared.annexA three six

theorem least_order : ∃ r, IsCycleRamseyNumber 63 r ∧ r≤249 := TeamC63Prepared.least_order three six

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC63
