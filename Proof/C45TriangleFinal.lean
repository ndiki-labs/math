module
import all Odd22TriangleDeparture
import all Odd22TriangleClose4
import all Odd22BipartiteBridge

namespace Erdos556External.C45TriangleFinal

theorem triangle : Odd22CycleMixed.Triangle :=
  Odd22TriangleDeparture.branch Odd22TriangleClose4.weak

theorem bipartite : Odd22LateDeparture.BipartiteAdvance :=
  Odd22BipartiteBridge.bipartite

#check triangle
#check bipartite
#print axioms triangle
#print axioms bipartite

end Erdos556External.C45TriangleFinal
