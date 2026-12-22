module
import all Odd22LateDeparture
import all Odd22TriangleDeparture

namespace Erdos556External.Odd22BipartiteBridge
open SimpleGraph Erdos556.OddWindows

theorem bipartite : Odd22LateDeparture.BipartiteAdvance := by
  intro V _ G lower upper minimum connected part proper p P first last
  let s : Fin 178 := ⟨Fintype.card V,by omega⟩
  have noTriangle (x y z : V) (a : G.Adj x y) (b : G.Adj x z) : ¬G.Adj y z := by
    intro c
    have first := proper _ _ a
    have second := proper _ _ b
    have third := proper _ _ c
    cases ex : part x <;> cases ey : part y <;> cases ez : part z <;> simp_all
  exact Odd22TriangleDeparture.bipartite_extend G s rfl lower minimum connected noTriangle P first last

#print axioms bipartite
end Erdos556External.Odd22BipartiteBridge
