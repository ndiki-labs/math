module
import all RamseyC12.Bounds
import all RamseyC12.Counting

namespace RamseyC12

/-- The degree floor now follows from the graph definitions, with no
assumed deletion identity. -/
theorem minimal_degree_floor (G : Graph n) (hm : MinimalAbove ceiling G)
    (hn : 23 ≤ n) (x : Fin n) : step n + 1 ≤ G.degree x := by
  obtain ⟨f, hf, _, hp⟩ := G.exists_vertex_deletion x
  have h := degree_floor_of_deletion ceiling G hm (by omega)
    (ceiling_monotone_step n hn) f hf (G.degree x) hp
  have hs := ceiling_step n hn
  omega

theorem minimal_degree_table (G : Graph n) (hm : MinimalAbove ceiling G)
    (lo : 23 ≤ n) (hi : n ≤ 45) (x : Fin n) :
    (n ≤ 35 → n + 2 ≤ 3 * G.degree x) ∧
    (36 ≤ n → 10 ≤ G.degree x) ∧
    (44 ≤ n → 11 ≤ G.degree x) := by
  have hd := minimal_degree_floor G hm lo x
  have ht := degree_table ⟨n, by omega⟩ lo
  dsimp at ht
  omega

/-- Orders below twelve need no external extremal theorem. -/
theorem small_order_bound_below12 (G : Graph n) (hn : n < 12) :
    G.edgeCount ≤ ceiling n := by
  have hc : ceiling n = smallCap n := by
    cases n with
    | zero => rfl
    | succ n => simp [ceiling, show n + 1 ≤ 22 by omega]
  rw [hc, smallCap, ite_eq_left hn]
  exact G.edgeCount_le_complete

end RamseyC12
