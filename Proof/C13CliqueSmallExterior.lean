module
import all C13DenseColourExact
import all C12RimSplice
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! Christian Hissibini, private. The small remainder after the first
twelve vertices of a shortest clique ear inherits the prohibition of C13. -/
namespace Erdos556External.C13CliqueSmallExterior

open RamseyC12 C12ShortCircumference
open RamseyC9 (VertexSubset)
open ExteriorBlockReduction (ContainsExact exact_cycle_of_induced)
set_option autoImplicit false
set_option maxRecDepth 16384

private theorem per_order : ∀ b : Fin 28,C13BlockBudget.oddCap b.val≤7*(b.val-1) := by
  decide +kernel

theorem linear_sharp {n : Nat} (G : Graph n) (small : n≤27) (avoid : ¬G.ContainsCycle 13) :
    G.edgeCount≤7*(n-1) := by
  let H := relation G
  have noCycle : ¬ContainsExact H 13 := fun C=>avoid ((C12RimSplice.exact_iff G).mp C)
  obtain ⟨D⟩ := H.exists_blockDecomposition
  have part (B : VertexSubset n) (member : B∈D.blocks) :
      (H.induced B.vertex).edgeCount≤7*(B.order-1) := by
    have bSize : B.order≤27 := B.order_le.trans small
    have numeric := per_order ⟨B.order,by omega⟩
    rcases D.connected B member with h|connected
    · have counted : (H.induced B.vertex).edgeCount≤(RamseyC9.edgePairs B.order).length :=
        List.countP_le_length
      exact counted.trans (show (RamseyC9.edgePairs B.order).length≤7*(B.order-1) by rw [h];decide)
    have smallGraph := C13DenseColourExact.local_bound B.order (by omega) _ connected
      (fun C=>noCycle (exact_cycle_of_induced H B.vertex B.injective C))
    exact smallGraph.trans numeric
  have total : (D.blocks.map (fun B=>(H.induced B.vertex).edgeCount)).sum≤
      (D.blocks.map (fun B=>7*(B.order-1))).sum :=
    List.sum_le_sum (fun B mem=>part B mem)
  have factor (L : List (VertexSubset n)) :
      (L.map (fun B=>7*(B.order-1))).sum=7*(L.map (fun B=>B.order-1)).sum := by
    induction L with
    | nil => rfl
    | cons B tail ih => simp [ih,Nat.mul_add]
  rw [factor,←D.edge_sum,edge_count G] at total
  have stock := D.vertex_budget
  omega

theorem linear {n : Nat} (G : Graph n) (small : n≤27) (avoid : ¬G.ContainsCycle 13) :
    G.edgeCount≤7*n :=
  (linear_sharp G small avoid).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

#print axioms linear_sharp
#print axioms linear
end Erdos556External.C13CliqueSmallExterior
