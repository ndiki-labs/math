module
public meta import Lean.PrivateName
import all C13CliqueNineShortBudget
import all C13DenseColourExact
import all C12RimSplice

/-! Christian Hissibini, private. The established C13 capacity packs
the real blocks of the at-most-28-vertex remainder of a long return. -/
namespace Erdos556External.C13CliqueNineRemainder

open RamseyC12 C13BlockBudget
open RamseyC9 (VertexSubset)
open C12ShortCircumference (relation edge_count)
open ExteriorBlockReduction (ContainsExact exact_cycle_of_induced)
set_option autoImplicit false
set_option maxRecDepth 16384

macro "packingFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BlockBudget name.getId))

def cap (m : Nat) : Nat := allowance 35 (m-1)

private theorem packed {n : Nat} (G : RamseyC9.Graph n) (room : n≤28)
    (avoid : ¬ContainsExact G 13) : G.edgeCount≤cap n := by
  obtain ⟨D⟩ := G.exists_blockDecomposition
  let c (B : VertexSubset n) := B.order-1
  let v (B : VertexSubset n) := (G.induced B.vertex).edgeCount
  have stock : (D.blocks.map c).sum≤n-1 := D.vertex_budget
  have tallied := (packingFact% Erdos556External.C13BlockBudget.packing) 35 (Or.inl rfl)
    D.blocks c v (by omega) (fun B mem=>by
      have order := D.order_ge_two B mem
      have top := B.order_le
      have exactOrder : c B+1=B.order := by dsimp [c];omega
      rw [exactOrder]
      refine ⟨by dsimp [c];omega,by omega,?_⟩
      rcases D.connected B mem with size|two
      · have complete : v B≤(RamseyC9.edgePairs B.order).length := List.countP_le_length
        exact complete.trans (show (RamseyC9.edgePairs B.order).length≤oddCap B.order by rw [size];decide)
      exact C13DenseColourExact.local_bound B.order (by omega) _ two
        (fun cycle=>avoid (exact_cycle_of_induced G B.vertex B.injective cycle)))
  have cap' := (packingFact% Erdos556External.C13BlockBudget.monotone35)
    ⟨(D.blocks.map c).sum,by omega⟩ ⟨n-1,by omega⟩ stock
  exact D.edge_sum ▸ tallied.trans cap'

theorem paid {n : Nat} (G : Graph n) (S : Finset (Fin n)) (room : S.card≤28)
    (avoid : ¬G.ContainsCycle 13) : G.edgeCountIn S.toList≤cap S.card := by
  obtain ⟨g,once,eq⟩ := G.induced_from_list S.toList S.nodup_toList
  let H := G.induced g once
  have avoid' : ¬ContainsExact (relation H) 13 := by
    intro cycle
    obtain ⟨w,inj,links⟩ := (C12RimSplice.exact_iff H).mp cycle
    exact avoid ⟨g∘w,once.comp inj,links⟩
  have fit : S.toList.length≤28 := by simpa using room
  have money := packed (relation H) fit avoid'
  rw [edge_count] at money
  change H.edgeCount≤cap S.toList.length at money
  rw [←eq]
  exact money.trans_eq (congrArg cap (Finset.length_toList S))

#print axioms paid
end Erdos556External.C13CliqueNineRemainder
