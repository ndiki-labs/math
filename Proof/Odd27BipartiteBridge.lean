module
import all Odd27LateDeparture
import all Odd27TriangleDeparture

namespace Erdos556External.Odd27BipartiteBridge
open SimpleGraph Erdos556.OddWindows

theorem bipartite : Odd27LateDeparture.BipartiteAdvance := by
  intro V _ G lower upper minimum connected part proper p P first last
  let s : Fin 218 := ⟨Fintype.card V,by omega⟩
  have noTriangle (x y z : V) (a : G.Adj x y) (b : G.Adj x z) : ¬G.Adj y z := by
    intro c
    have first := proper _ _ a
    have second := proper _ _ b
    have third := proper _ _ c
    cases ex : part x <;> cases ey : part y <;> cases ez : part z <;> simp_all
  exact Odd27TriangleDeparture.bipartite_extend G s rfl lower minimum connected noTriangle P first last

#print axioms bipartite
end Erdos556External.Odd27BipartiteBridge
