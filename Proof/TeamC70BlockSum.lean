module
import all RamseyC9.LongCycleBlocks13

/-! Private Erdős #556 handoff under Christian Hissibini. Sum the linear
circumference cap over the actual blocks and their vertex budget. -/
namespace Erdos556External.TeamC70BlockSum

open RamseyC9
set_option autoImplicit false

private theorem map_sum_le {α : Type} (xs : List α) (f g : α → Nat)
    (each : ∀ a ∈ xs, f a ≤ g a) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons v tail ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (each v (by simp)) (ih (fun a ha => each a (List.mem_cons_of_mem v ha)))

private theorem sum_scale {α : Type} (xs : List α) (f : α → Nat) (k : Nat) :
    (xs.map (fun a => k * f a)).sum = k * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a tail ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]

theorem circumference_bound {N : Nat} (G : Graph N)
    (avoidLong : ¬ G.HasCycleAtLeast 70)
    (blockBound : ∀ (s : Nat) (B : Graph s), B.IsTwoConnected →
      ¬ B.HasCycleAtLeast 70 → 2 * B.edgeCount ≤ 69 * (s - 1)) :
    2 * G.edgeCount ≤ 69 * (N - 1) := by
  obtain ⟨decomposition⟩ := G.exists_blockDecomposition
  let edges (B : VertexSubset N) := (G.induced B.vertex).edgeCount
  let cost (B : VertexSubset N) := B.order - 1
  have each (B : VertexSubset N) (member : B ∈ decomposition.blocks) :
      2 * edges B ≤ 69 * cost B := by
    rcases decomposition.connected B member with two | connected
    · have capped := (G.induced B.vertex).edge_count_le_small_bound (by omega)
      have normal : cycleFreeEdgeBound B.order = 1 := by rw [two]; rfl
      rw [normal] at capped
      simpa [edges, cost, two] using (show 2 * (G.induced B.vertex).edgeCount ≤ 69 by omega)
    · apply blockBound B.order (G.induced B.vertex) connected
      rintro ⟨len, lower, vertices, distinct, rim⟩
      exact avoidLong ⟨len, lower, B.vertex ∘ vertices, B.injective.comp distinct, rim⟩
  have summed := map_sum_le decomposition.blocks (fun B => 2 * edges B)
    (fun B => 69 * cost B) each
  rw [sum_scale, sum_scale] at summed
  have budget : (decomposition.blocks.map cost).sum ≤ N - 1 := decomposition.vertex_budget
  rw [decomposition.edge_sum]
  exact Nat.le_trans summed (Nat.mul_le_mul_left 69 budget)

theorem long_cycle_at_order139 (G : Graph 139) (dense : 4763 ≤ G.edgeCount)
    (blockBound : ∀ (s : Nat) (B : Graph s), B.IsTwoConnected →
      ¬ B.HasCycleAtLeast 70 → 2 * B.edgeCount ≤ 69 * (s - 1)) :
    G.HasCycleAtLeast 70 := by
  apply Classical.byContradiction
  intro avoidLong
  have bound := circumference_bound G avoidLong blockBound
  omega

#check long_cycle_at_order139
#print axioms circumference_bound
#print axioms long_cycle_at_order139
end Erdos556External.TeamC70BlockSum
