module
import all TeamC69Assembly
import all Odd34AdvanceBundle

namespace Erdos556External.TeamC69Prepared

open Erdos556
set_option autoImplicit false

theorem ramsey_from_short_detours (ordinary : Odd34CloseDetour12.ShortDetours)
    (five : Odd34TriangleClose10.FiveDetour) (six : Odd34TriangleClose10.SixDetour) :
    RamseyProperty 69 273 :=
  TeamC69Assembly.ramsey (Odd34AdvanceBundle.build ordinary five six)

#check @ramsey_from_short_detours
#print axioms ramsey_from_short_detours
end Erdos556External.TeamC69Prepared
