module
public meta import Lean.PrivateName
import all Erdos556External.StrictQuarterCycles
import all Erdos556External.KopylovEven
import all TeamC42BlockSum

/-! Christian Hissibini, private. A circumference estimate followed by
the certified strict-quarter interpolation, specialized to eight. -/
namespace Erdos556External.C8StrictQuarterCore
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

macro "c8ListSumFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `TeamC42BlockSum name.getId))

private theorem small_block {s : Nat} (G : Graph s) (small : s≤7) :
    G.edgeCount≤4*(s-1) := by
  have sum := G.degree_sum (List.finRange s)
  rw [G.edgeCountIn_finRange] at sum
  have rows : ((List.finRange s).map (G.degreeIn (List.finRange s))).sum≤s*(s-1) := by
    have each (i : Fin s) (_ : i∈List.finRange s) : G.degreeIn (List.finRange s) i≤s-1 := by
      have bound := G.degreeIn_le_pred_length (List.mem_finRange i)
      rwa [List.length_finRange] at bound
    simpa only [List.length_finRange] using CutEdgeBudget.row_sum_le (List.finRange s)
      (G.degreeIn (List.finRange s)) (s-1) each
  have cap : s*(s-1)≤7*(s-1) := Nat.mul_le_mul_right _ small
  omega

private theorem block_bound {s : Nat} (G : Graph s) (connected : G.IsTwoConnected)
    (avoid : ¬G.HasCycleAtLeast 8) : G.edgeCount≤4*(s-1) := by
  by_cases small : s≤7
  · exact small_block G small
  have cap := KopylovEven.kopylov_even (m := 4) G (by decide) (by omega) connected avoid
  change G.edgeCount≤max (10+3*(s-4-1)) (15+2*(s-2*4+2)) at cap
  exact cap.trans (max_le (by omega) (by omega))

theorem long_of_dense {n : Nat} (G : Graph n) (density : 4*(n-1)<G.edgeCount) :
    G.HasCycleAtLeast 8 := by
  by_contra avoid
  obtain ⟨decomposition⟩ := G.exists_blockDecomposition
  let edges (B : VertexSubset n) := (G.induced B.vertex).edgeCount
  let cost (B : VertexSubset n) := B.order - 1
  have each (B : VertexSubset n) (member : B∈decomposition.blocks) : edges B≤4*cost B := by
    rcases decomposition.connected B member with two|connected
    · have capped := (G.induced B.vertex).edge_count_le_small_bound (by omega)
      have normal : cycleFreeEdgeBound B.order=1 := by rw [two];rfl
      rw [normal] at capped
      simpa [edges,cost,two] using (show (G.induced B.vertex).edgeCount≤4 by omega)
    apply block_bound _ connected
    rintro ⟨len,lower,vertices,distinct,rim⟩
    exact avoid ⟨len,lower,B.vertex ∘ vertices,B.injective.comp distinct,rim⟩
  have summed := (c8ListSumFact% Erdos556External.TeamC42BlockSum.map_sum_le)
    decomposition.blocks edges (fun b=>4*cost b) each
  rw [(c8ListSumFact% Erdos556External.TeamC42BlockSum.sum_scale)] at summed
  have budget : (decomposition.blocks.map cost).sum≤n-1 := decomposition.vertex_budget
  rw [decomposition.edge_sum] at density
  change 4*(n-1)<(decomposition.blocks.map edges).sum at density
  omega

theorem contains_of_dense {n : Nat} (G : Graph n) (large : 4*(n-1)<G.edgeCount)
    (quarter : n*n<4*G.edgeCount) : ContainsExact G 8 :=
  StrictQuarterCycles.strict_quarter_cycle_interpolation G quarter 8 (by decide) (long_of_dense G large)

#print axioms contains_of_dense
end Erdos556External.C8StrictQuarterCore
