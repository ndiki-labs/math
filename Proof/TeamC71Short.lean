module
import all TeamC71Prepared
import all Odd35FourDetour

namespace Erdos556External.TeamC71Short

open Erdos556
set_option autoImplicit false

theorem ramsey_from_triangle_six (six : Odd35TriangleClose11.SixDetour) : RamseyProperty 71 281 :=
  TeamC71Prepared.ramsey_from_short_detours Odd35FourDetour.extend six

#check ramsey_from_triangle_six
#print axioms ramsey_from_triangle_six
end Erdos556External.TeamC71Short
