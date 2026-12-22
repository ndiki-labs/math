module
import all Odd24BipartiteBridge
import all Odd24CycleMixed

namespace Erdos556External.Odd24TriangleAudit

theorem triangle : Odd24CycleMixed.Triangle := Odd24TriangleDeparture.extend
theorem bipartite : Odd24LateDeparture.BipartiteAdvance := Odd24BipartiteBridge.bipartite

#check triangle
#check bipartite
#print axioms triangle
#print axioms bipartite

end Erdos556External.Odd24TriangleAudit
