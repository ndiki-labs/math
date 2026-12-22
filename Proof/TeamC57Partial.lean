module
import all Odd28OrdinaryRaccord

namespace Erdos556External.TeamC57Partial
open Erdos556
set_option autoImplicit false

theorem ramsey (ordinary : Odd28CycleMixed.Ordinary) : RamseyProperty 57 225 :=
  Odd28LateDeparture.ramsey Odd28CycleMixed.bipartite (Odd28CycleMixed.oracle ordinary)

theorem ramsey_from_routes (middle : Odd28OrdinaryRaccord.MiddleCloser)
    (long : Odd28OrdinaryRaccord.Long) : RamseyProperty 57 225 :=
  ramsey (Odd28OrdinaryRaccord.ordinary middle long)

#print axioms ramsey
#print axioms ramsey_from_routes
end Erdos556External.TeamC57Partial
