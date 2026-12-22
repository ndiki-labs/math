module
import all Odd19CycleMixed
import all Odd19LateDeparture
import all C39TriangleDeparture

namespace Erdos556External.C39TriangleInterfaces
open SimpleGraph Erdos556.OddWindows
set_option autoImplicit false

theorem triangle : Odd19CycleMixed.Triangle := by
  intro V _ G s order lo minimum connected t p T B nontriangle before
  exact C39TriangleDeparture.extend G s order lo minimum connected T B nontriangle before

theorem bipartite : Odd19LateDeparture.BipartiteAdvance := by
  intro V _ G lower upper minimum connected part proper p P first last
  let s : Fin 154 := ⟨Fintype.card V,by omega⟩
  have noTriangle (x y z : V) (a : G.Adj x y) (b : G.Adj x z) : ¬G.Adj y z := by
    intro c
    have first := proper _ _ a
    have second := proper _ _ b
    have third := proper _ _ c
    cases ex : part x <;> cases ey : part y <;> cases ez : part z <;> simp_all
  exact C39TriangleDeparture.bipartite_extend G s rfl lower minimum connected noTriangle P first last

#print axioms triangle
#print axioms bipartite
end Erdos556External.C39TriangleInterfaces
