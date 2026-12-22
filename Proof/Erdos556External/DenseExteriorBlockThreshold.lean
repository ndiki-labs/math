module
public meta import Lean.PrivateName
import all Erdos556External.DenseExteriorBlock26
import all Erdos556External.InitialHereditaryCore

/-! Christian Hissibini, private candidate. The exact block edge
partition and vertex budget recruit the dense induced block at the
degree threshold selected for the real departure. -/
namespace Erdos556External.DenseExteriorBlockThreshold

open RamseyC9 DenseExteriorBlock26
set_option autoImplicit false

macro "denseBlockFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.DenseExteriorBlock26 name.getId))

theorem recruit_dense_block {n threshold : Nat} (G : Graph n) (large : 3≤threshold)
    (dense : (threshold-1)*(n-1)<2*G.edgeCount) :
    ∃ b : VertexSubset n, threshold≤b.order ∧ (G.induced b.vertex).IsTwoConnected ∧
      (threshold-1)*(b.order-1)<2*(G.induced b.vertex).edgeCount := by
  classical
  obtain ⟨D⟩ := G.exists_blockDecomposition
  have existsDense :
      ∃ b∈D.blocks, (threshold-1)*(b.order-1)<2*(G.induced b.vertex).edgeCount := by
    by_contra absent
    have each (b : VertexSubset n) (member : b∈D.blocks) :
        2*(G.induced b.vertex).edgeCount≤(threshold-1)*(b.order-1) := by
      apply Nat.le_of_not_gt
      intro exceeds
      exact absent ⟨b,member,exceeds⟩
    have total := (denseBlockFact% Erdos556External.DenseExteriorBlock26.sum_compare) D.blocks
      (fun b => 2*(G.induced b.vertex).edgeCount) (fun b => (threshold-1)*(b.order-1)) each
    rw [(denseBlockFact% Erdos556External.DenseExteriorBlock26.sum_scaled),
      (denseBlockFact% Erdos556External.DenseExteriorBlock26.sum_scaled), ←D.edge_sum] at total
    have budget := Nat.mul_le_mul_left (threshold-1) D.vertex_budget
    omega
  obtain ⟨b,member,denseBlock⟩ := existsDense
  have atLeastTwo := D.order_ge_two b member
  have complete : (G.induced b.vertex).edgeCount≤Nat.choose b.order 2 :=
    (exteriorCompleteFact% Erdos556External.ExteriorLargeBlocks.complete_bound) (G.induced b.vertex)
  have doubled := Nat.mul_le_mul_left 2 complete
  rw [InitialHereditaryCore.choose_twice] at doubled
  have enough : threshold≤b.order := by
    apply Nat.le_of_not_gt
    intro tooSmall
    have product := Nat.mul_le_mul_right (b.order-1) (show b.order≤threshold-1 by omega)
    omega
  have connected : (G.induced b.vertex).IsTwoConnected := by
    rcases D.connected b member with small | connected
    · omega
    · exact connected
  exact ⟨b,enough,connected,denseBlock⟩

theorem recruit_from_minimum {n threshold : Nat} (positive : 1≤n) (G : Graph n)
    (large : 3≤threshold) (minimum : ∀ v, threshold-1≤G.degreeIn (List.finRange n) v) :
    ∃ b : VertexSubset n, threshold≤b.order ∧ (G.induced b.vertex).IsTwoConnected ∧
      (threshold-1)*(b.order-1)<2*(G.induced b.vertex).edgeCount := by
  have degreeSum (xs : List (Fin n)) :
      (threshold-1)*xs.length≤(xs.map (G.degreeIn (List.finRange n))).sum := by
    induction xs with
    | nil => simp
    | cons x xs previous =>
      have head := minimum x
      simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]
      omega
  have total := degreeSum (List.finRange n)
  rw [G.degree_sum] at total
  simp only [List.length_finRange, G.edgeCountIn_finRange] at total
  have strict := Nat.mul_lt_mul_of_pos_left (show n-1<n by omega) (show 0<threshold-1 by omega)
  exact recruit_dense_block G large (Nat.lt_of_lt_of_le strict total)

#print axioms recruit_from_minimum

end Erdos556External.DenseExteriorBlockThreshold
