module
import all Odd21CycleMixed
import all Odd21LateDeparture
import all C43TriangleDeparture

namespace Erdos556External.C43TriangleInterfaces
open SimpleGraph Erdos556.OddWindows
set_option autoImplicit false

theorem triangle : Odd21CycleMixed.Triangle := by
  intro V _ G s order lo minimum connected t p T B nontriangle before
  exact C43TriangleDeparture.extend G s order lo minimum connected T B nontriangle before

theorem bipartite : Odd21LateDeparture.BipartiteAdvance := by
  intro V _ G lower upper minimum connected part proper p P first last
  let s : Fin 170 := ⟨Fintype.card V,by omega⟩
  have noTriangle (x y z : V) (a : G.Adj x y) (b : G.Adj x z) : ¬G.Adj y z := by
    intro c
    have first := proper _ _ a
    have second := proper _ _ b
    have third := proper _ _ c
    cases ex : part x <;> cases ey : part y <;> cases ez : part z <;> simp_all
  exact C43TriangleDeparture.bipartite_extend G s rfl lower minimum connected noTriangle P first last

#print axioms triangle
#print axioms bipartite
end Erdos556External.C43TriangleInterfaces
