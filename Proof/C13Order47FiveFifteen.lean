module
import all C13Order47FiveFifteenGeometry
import all C13Order47FiveFifteenTariffs
import all C13Order47FiveFifteenRows

namespace Erdos556External.C13Order47FiveFifteen

open RamseyC12
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
set_option autoImplicit false

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (five : T.a=2)
    (length : T.route.length=15) (width : (exterior T).card=26)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount) : False :=
  excludes_of_budget T five length width avoid dense
    C13Order47FiveFifteenNumbers.checked C13Order47FiveFifteenNumbers.cases

#print axioms excludes
end Erdos556External.C13Order47FiveFifteen
